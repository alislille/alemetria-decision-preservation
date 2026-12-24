module

public import Decisions

@[expose] public section

#print P102.Eligible
#print P102.Iso
#print P102.Local
#print P102.hist
#print P102.dist
#print P102.Cover
#print P102.Sufficient
#print P102.DecisionSufficient
#check P102.iso_iff
#check P102.minimal_kernel
#check P102.light_exact
#check P102.covered_iso
#check P102.upper
#check P102.sharp_witness
#check P102.lower
#check P102.theorem1
#check P102.exact_threshold
#check P102.decision_threshold
#print axioms P102.layer_sum
#print axioms P102.parity_count
#print axioms P102.light_lt_heavy
#print axioms P102.hist_sum
#print axioms P102.hist_mass
#print axioms P102.iso_symm
#print axioms P102.iso_mono
#print axioms P102.iso_cover
#print axioms P102.iso_iff
#print axioms P102.hist_erase
#print axioms P102.hist_extremes
#print axioms P102.alternating
#print axioms P102.minimal_kernel
#print axioms P102.kernel_width
#print axioms P102.cover_bound
#print axioms P102.light_center
#print axioms P102.core_exists
#print axioms P102.pad_pair
#print axioms P102.light_min
#print axioms P102.minimal_eligible
#print axioms P102.covered_iso
#print axioms P102.upper
#print axioms P102.core_trace
#print axioms P102.cores_local
#print axioms P102.light_exact
#print axioms P102.heavy_excluded
#print axioms P102.sharp_witness
#print axioms P102.lower
#print axioms P102.mem_candidates
#print axioms P102.eligible_two
#print axioms P102.max_formula
#print axioms P102.sufficient_iff
#print axioms P102.theorem1
#print axioms P102.exact_threshold
#print axioms P102.dist_hamming
#print axioms P102.row_center
#print axioms P102.transfers_iff
#print axioms P102.decision_equiv
#print axioms P102.decision_threshold
-- Regression checks of the evaluations recorded in the original release.
example : [2,4,6,8].map P102.a = [0,1,5,22] := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
example : [(1,0),(4,1),(16,2),(16,5),(64,22)].map (fun x => P102.L x.1 x.2) = [2,4,4,6,8] := by decide
