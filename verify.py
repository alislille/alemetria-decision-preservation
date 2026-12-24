"""Clean Lean build and replay; no proof or decision is delegated to Python."""
from pathlib import Path
import sys, subprocess as sp, tempfile, os, re, json, hashlib

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
ML = Path(sys.argv[1]).resolve()
modules = "Basic Layers Mass Isometry Parity Radius Core Bounds Sharp Theorem Decisions".split()
assertions = []
def say(*args):
    print(*args, flush=True)
def need(test, msg):
    if not test: raise SystemExit(msg)
def run(args, echo=True):
    p = sp.run(args, cwd=SRC, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if p.stdout and (echo or p.returncode): say(p.stdout.rstrip())
    if p.returncode: raise SystemExit("Exit %s: %s" % (p.returncode, args[0]))
    return p.stdout
env = os.environ.copy()
for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
    env.pop(var, None)
env["LEAN_NUM_THREADS"] = "1"
need(sys.argv[2:] in [[], ["--fresh"]], "Use bash check.sh [--fresh]")
ver = run(["lean","--version"])
need("version 4.33.1," in ver, "Expected Lean 4.33.1.")
need((ML/"lean-toolchain").read_bytes() == (ROOT/"lean-toolchain").read_bytes(), "Lean pin mismatch")
origin = (ROOT/"pins/mathlib-manifest.json").read_bytes()
need((ML/"lake-manifest.json").read_bytes() == origin, "Mathlib dependency manifest mismatch")
need(hashlib.sha256((ML/"lakefile.lean").read_bytes()).hexdigest() ==
     "9618b4491ba2a0ce2edde2cd29a6ff12974ccec5b331773ad0ae679cbebbc857", "Mathlib lakefile mismatch")
if (ML/".git").exists():
    actual = sp.check_output(["git","-C",str(ML),"rev-parse","HEAD"],text=True).strip()
    need(actual == "0df444a360eaa60ab8c11dca51a86af692955474","Incorrect Mathlib commit")
say("Mathlib v4.33.1; pinned dependency manifest:", hashlib.sha256(origin).hexdigest())
paths = [ML/".lake/packages"/p["name"]/".lake/build/lib/lean" for p in json.loads(origin)["packages"]]
paths += [ML/".lake/build/lib/lean"]
for entry in (ROOT/"pins/modules.txt").read_text().splitlines():
    need((paths[-1]/(entry.replace(".","/")+".olean")).is_file(), "Missing Mathlib cache: " + entry)
need({p.stem for p in SRC.glob("*.lean")} == set(modules+["Audit"]), "Unexpected source set")
priv = 0
for m in modules:
    txt = (SRC/(m+".lean")).read_text()
    need(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',txt),
         "Forbidden token: "+m)
    assertions += re.findall(r'^theorem\s+(\w+)', txt, re.M)
    priv += len(re.findall(r'^private theorem ', txt, re.M))
say("Source scan:", len(assertions), "public theorems;", priv, "private helper theorems.")
with tempfile.TemporaryDirectory(prefix="P102-clean-") as ws:
    out=Path(ws)
    need(not list(out.iterdir()),"Not a clean build")
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in [out,*paths])
    say("Empty output directory. Search paths: only new output, Mathlib packages and toolchain.")
    for m in modules+["Audit"]:
        say("COMPILE", m+".lean")
        log = run(["lean","-j1","-M2600","-DwarningAsError=true","-o",str(out/(m+".olean")),m+".lean"])
        need((out/(m+".olean")).is_file(),"No object file: "+m)
    allowed={"propext","Classical.choice","Quot.sound"}
    for name in assertions:
        key = "'P102."+name+"'"
        pattern = re.escape(key)+r" depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern,log)
        if match:
            seen = {a.strip() for a in match[1].split(",") if a.strip()}
            need(seen.issubset(allowed), "Unexpected axioms: "+str(seen))
        else:
            need(key+" does not depend on any axioms" in log, "No axiom report: "+name)
    say("AXIOMS PASS:", len(assertions), "public theorems; no project axiom.")
    for m in modules:
        say("REPLAY",m)
        run(["leanchecker","-v",m])
    if "--fresh" in sys.argv:
        say("FRESH REPLAY incl. dependencies: Decisions")
        run(["leanchecker","-v","--fresh","Decisions"])
    bad = out/"Negative.lean"
    bad.write_text("import Decisions\nexample : False := by exact True.intro\n")
    neg = sp.run(["lean","-j1",str(bad)],cwd=SRC,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    need(neg.returncode != 0 and "type mismatch" in neg.stdout.lower() and
         "False" in neg.stdout and "True" in neg.stdout, "Negative control did not fail as expected")
    say("NEGATIVE CONTROL PASS: True.intro rejected as a proof of False; exit",neg.returncode)
say("PASS: clean Lean build; kernel replay; axiom whitelist; negative control.")
