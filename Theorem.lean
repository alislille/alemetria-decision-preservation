module

public import Sharp

@[expose] public section

/-!
P102 (Theorem 1 of the Russian preprint, §3).
The term L is computed from the finite list of binomial tests, not
defined via Sufficient. The least and greatest claims are proved separately.
-/
namespace P102
open Finset

instance eligibleDecidablePred (d t : ℕ) : DecidablePred (Eligible d t) := fun k => by
  unfold Eligible
  infer_instance

def candidates (d t : ℕ) : Finset ℕ :=
  (range (d+2)).filter (Eligible d t)

/-- Right-hand side of Theorem 1.  The empty case is unreachable for d ≥ 1. -/
def L (d t : ℕ) : ℕ :=
  if h : (candidates d t).Nonempty then (candidates d t).max' h else 0

variable {d t r k : ℕ}

theorem mem_candidates : k ∈ candidates d t ↔ Eligible d t k := by
  simp only [candidates, mem_filter, mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hw := h.2.2.1
  have hp : k - 2 < 2 ^ (k - 2) := Nat.lt_two_pow_self
  omega

theorem eligible_two (hd : 1 ≤ d) : Eligible d t 2 := by
  have ha : a 2 = 0 := by decide
  exact ⟨by decide, by decide, hd, ha ▸ Nat.zero_le _⟩

theorem max_formula (hd : 1 ≤ d) : IsGreatest {k | Eligible d t k} (L d t) := by
  have hn : (candidates d t).Nonempty := ⟨2, mem_candidates.mpr (eligible_two hd)⟩
  rw [L, dif_pos hn]
  exact ⟨mem_candidates.mp (max'_mem _ hn), fun k hk =>
    le_max' _ k (mem_candidates.mpr hk)⟩

/-- Pointwise characterization, including every possible order r. -/
theorem sufficient_iff (hd : 1 ≤ d) : Sufficient d t r ↔ L d t ≤ r := by
  refine ⟨fun h => lower h (max_formula hd).1, fun h => upper ?_⟩
  exact fun k hk => le_trans ((max_formula hd).2 hk) h

/-- Theorem 1: the maximum in the article is the *least* universally
sufficient order for all integer budgets from 0 through t simultaneously. -/
theorem theorem1 (d t : ℕ) (hd : 1 ≤ d) :
    IsGreatest {k | Eligible d t k} (L d t) ∧
    IsLeast {r | Sufficient d t r} (L d t) :=
  ⟨max_formula hd, (sufficient_iff hd).mpr le_rfl,
    fun _ hr => (sufficient_iff hd).mp hr⟩

/-- Equality form. The left side is characterized independently, via
the universal implication about the two families of compatible groups. -/
theorem exact_threshold (d t r : ℕ) (hd : 1 ≤ d) :
    IsLeast {n | Sufficient d t n} r ↔ r = L d t := by
  constructor
  · intro hr
    exact le_antisymm (hr.2 (theorem1 d t hd).2.1) ((theorem1 d t hd).2.2 hr.1)
  · rintro rfl
    exact (theorem1 d t hd).2

end P102
