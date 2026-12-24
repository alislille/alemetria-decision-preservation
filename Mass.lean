module

public import Basic

@[expose] public section

namespace P102
open Finset

variable {H J : Type} [DecidableEq H] [Fintype J]

/-- Sum over a histogram by going back to the two polarities of each column. -/
theorem hist_sum (X : J → Finset H) (S : Finset H) (f : Finset H → ℕ) :
    (∑ v ∈ S.powerset, hist X S v * f v) = ∑ j, (f (S ∩ X j) + f (S \ X j)) := by
  simp only [hist, Finset.sum_mul, add_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]
  have h₁ : S ∩ X j ⊆ S := inter_subset_left
  have h₂ : S \ X j ⊆ S := sdiff_subset
  simp [ite_mul, h₁, h₂]

/-- With both polarities counted the mass is twice the width. -/
theorem hist_mass (X : J → Finset H) (S : Finset H) :
    (∑ v ∈ S.powerset, hist X S v) = 2 * Fintype.card J := by
  simpa [mul_comm, Nat.succ_eq_add_one] using hist_sum X S (fun _ => 1)

end P102
