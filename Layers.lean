module

public import Basic

@[expose] public section

/-! The two binomial identities needed for the parity kernels of Theorem 1. -/

open Finset
namespace P102
theorem layer_sum {H : Type} [DecidableEq H] (S : Finset H) (f : ℕ → ℕ) :
    (∑ v ∈ S.powerset, f v.card) =
      ∑ j ∈ Finset.range (S.card+1), S.card.choose j * f j := by
  classical
  rw [Finset.powerset_card_biUnion, Finset.sum_biUnion (S.pairwise_disjoint_powersetCard.set_pairwise _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ v ∈ powersetCard i S, f v.card) = ∑ _v ∈ powersetCard i S, f i := by
      exact Finset.sum_congr rfl fun v hv ↦ congrArg f (Finset.mem_powersetCard.mp hv).2
    _ = _ := by simp [Finset.card_powersetCard]

private theorem binomStep {R : Type*} [Semiring R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ range (n+2), ((n+1).choose j : R) * f j) =
      ∑ j ∈ range (n+1), (n.choose j : R) * (f j + f (j+1)) := by
  rw [Finset.sum_choose_succ_mul (fun j _ ↦ f j) n]
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem parity_count {H : Type} [DecidableEq H] (S : Finset H) (h : 2 ≤ S.card) (s : ℕ) :
    (∑ v ∈ S.powerset, if v.card%2 = s%2 then 1 else 0) = 2 * 2^(S.card-2) := by
  rw [layer_sum S (fun n ↦ if n%2=s%2 then 1 else 0)]
  obtain ⟨n, hn⟩ : ∃ n, S.card = (n+1)+1 := ⟨S.card-2, by omega⟩
  rw [hn]
  change (∑ j ∈ range ((n+1)+2), ((n+1)+1).choose j * (if j%2=s%2 then 1 else 0)) = _
  have hb := binomStep (R := ℕ) (fun j ↦ if j%2=s%2 then 1 else 0) (n+1)
  simp only [Nat.cast_id] at hb
  rw [hb]
  have hp (j : ℕ) : (if j%2=s%2 then 1 else 0) + (if (j+1)%2=s%2 then 1 else 0) = 1 := by
    split_ifs <;> omega
  simp_rw [hp, mul_one]
  rw [Nat.sum_range_choose, pow_succ, Nat.mul_comm]
  congr 1

private def signedCost (k s j : ℕ) : ℤ :=
  if j%2 = s%2 then (cost k j : ℤ) else -(cost k j : ℤ)

private theorem signed_total (k s : ℕ) :
    (∑ j ∈ range (k+1), (k.choose j : ℤ) * signedCost k s j) =
      (weight k s : ℤ) - (weight k (s+1) : ℤ) := by
  unfold weight
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub]
  unfold signedCost
  split_ifs <;> first | omega | simp_all

private theorem signed_second (l j : ℕ) (hj : j ≤ 2*l) :
    (signedCost (2*l+2) (l+1) j + signedCost (2*l+2) (l+1) (j+1)) +
      (signedCost (2*l+2) (l+1) (j+1) + signedCost (2*l+2) (l+1) (j+1+1)) =
      if j = l then 2 else 0 := by
  unfold signedCost cost
  split_ifs <;> omega

theorem light_lt_heavy {k : ℕ} (h : 2 ≤ k) (he : k%2 = 0) :
    weight k (k/2+1) < weight k (k/2) := by
  obtain ⟨l, hl⟩ : ∃ l, k = 2*l+2 := ⟨k/2-1, by omega⟩
  have hmid : (2*l+2)/2=l+1 := by omega
  rw [hl, hmid]
  have hm := signed_total (2*l+2) (l+1)
  change (∑ j ∈ range ((2*l+1)+2), ((2*l+1+1).choose j : ℤ) * signedCost (2*l+2) (l+1) j) = _ at hm
  rw [binomStep (R := ℤ), binomStep (R := ℤ)] at hm
  have hsum :
      (∑ j ∈ range (2*l+1), (Nat.choose (2*l) j : ℤ) *
        ((signedCost (2*l+2) (l+1) j + signedCost (2*l+2) (l+1) (j+1)) +
          (signedCost (2*l+2) (l+1) (j+1) + signedCost (2*l+2) (l+1) (j+1+1)))) =
      (Nat.choose (2*l) l : ℤ) * 2 := by
    calc
      _ = ∑ j ∈ range (2*l+1), if j=l then (Nat.choose (2*l) l : ℤ) * 2 else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [signed_second l j (by have := mem_range.mp hj; omega)]
        split_ifs with heq
        · subst j
          rfl
        · simp
      _ = _ := by simp [Finset.mem_range, show l < 2*l+1 by omega]
  rw [hsum] at hm
  have hp : 0 < Nat.choose (2*l) l := Nat.choose_pos (by omega)
  exact_mod_cast (show (weight (2*l+2) (l+1+1) : ℤ) < (weight (2*l+2) (l+1) : ℤ) by omega)

end P102

