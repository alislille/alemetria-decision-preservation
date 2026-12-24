#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ML="${MATHLIB_ROOT:-$PWD/.deps/mathlib4}"
if [[ -z "${MATHLIB_ROOT:-}" && ! -d "$ML" ]]; then
  command -v git >/dev/null
  git clone --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4.git "$ML"
  test "$(git -C "$ML" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  mapfile -t mods < pins/modules.txt
  ( cd "$ML"; lake exe cache get "${mods[@]}" )
fi
exec python3 verify.py "$ML" "$@"
