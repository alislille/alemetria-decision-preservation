module

public import Layers
public import Mass

@[expose] public section

/-! The per-column lower bound and the exact majority witness for the light kernel. -/

namespace P102
open Finset

variable {H J : Type} [DecidableEq H] [Fintype J]

private theorem split_card (S v : Finset H) :
    (S ∩ v).card + (S \ v).card = S.card := by
  rw [card_sdiff, inter_comm v S]
  have := card_le_card (inter_subset_left : S ∩ v ⊆ S)
  omega

private theorem split_cost (S v : Finset H) :
    cost S.card (S ∩ v).card = cost S.card (S \ v).card := by
  have h := split_card S v
  have h1 : S.card - (S ∩ v).card = (S \ v).card := by omega
  have h2 : S.card - (S \ v).card = (S ∩ v).card := by omega
  simpa only [cost, h1, h2] using min_comm (S ∩ v).card (S \ v).card

private theorem cost_le (S v : Finset H) (b : Bool) :
    cost S.card (S ∩ v).card ≤ ∑ i ∈ S, if (i ∈ v ↔ b = false) then 1 else 0 := by
  have h := split_card S v
  have h1 : S.card - (S ∩ v).card = (S \ v).card := by omega
  cases b
  · simp only [iff_true, sum_ite_mem, sum_const,
      nsmul_eq_mul, mul_one, cost, h1]
    exact min_le_left _ _
  · simp only [Bool.true_eq_false, iff_false, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      ← sdiff_eq_filter, cost, h1]
    exact min_le_right _ _

private theorem dist_total (X : J → Finset H) (S : Finset H) (c : J → Bool) :
    (∑ j, cost S.card (S ∩ X j).card) ≤ ∑ i ∈ S, dist X c i := by
  simp only [dist]
  rw [sum_comm]
  exact sum_le_sum fun j _ => cost_le S (X j) (c j)

theorem cover_bound (X : J → Finset H) (S : Finset H) (s q : ℕ) (hc : Cover X S q)
    (hh : ∀ v ⊆ S, v.card % 2 = s % 2 → 1 ≤ hist X S v) :
    weight S.card s ≤ 2 * S.card * q := by
  obtain ⟨c, hc⟩ := hc
  have ht : (∑ i ∈ S, dist X c i) ≤ S.card * q := by
    calc
      _ ≤ ∑ _i ∈ S, q := sum_le_sum hc
      _ = _ := by simp
  calc
    weight S.card s =
        ∑ v ∈ S.powerset, if v.card%2 = s%2 then cost S.card v.card else 0 :=
      (layer_sum S (fun j => if j%2 = s%2 then cost S.card j else 0)).symm
    _ ≤ ∑ v ∈ S.powerset, hist X S v * cost S.card v.card := by
      apply sum_le_sum
      intro v hv
      split
      · rename_i hv'
        simpa using Nat.mul_le_mul_right (cost S.card v.card) (hh v (mem_powerset.mp hv) hv')
      · exact Nat.zero_le _
    _ = ∑ j, (cost S.card (S ∩ X j).card + cost S.card (S \ X j).card) :=
        hist_sum X S (fun v => cost S.card v.card)
    _ = 2 * ∑ j, cost S.card (S ∩ X j).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← split_cost, two_mul]
    _ ≤ 2 * S.card * q := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 ((dist_total X S c).trans ht)

variable [Fintype H]

private theorem own_hist (X : J → Finset H) (j : J) : 1 ≤ hist X univ (X j) := by
  let f : J → ℕ := fun j' => (if univ ∩ X j' = X j then 1 else 0) +
    (if univ \ X j' = X j then 1 else 0)
  change 1 ≤ ∑ j', f j'
  have h1 : 1 ≤ f j := by simp [f]
  exact h1.trans (single_le_sum (fun (_ : J) _ => Nat.zero_le _) (mem_univ j))

private theorem no_tie (X : J → Finset H)
    (hh : ∀ v : Finset H, hist X univ v =
      if v.card % 2 = (Fintype.card H / 2 + 1) % 2 then 1 else 0) (j : J) :
    (X j).card ≠ Fintype.card H / 2 := by
  intro h
  have hp : (X j).card % 2 ≠ (Fintype.card H / 2 + 1) % 2 := by omega
  have ho := own_hist X j
  rw [hh, if_neg hp] at ho
  omega

private def rowScore (k : ℕ) (i : H) (v : Finset H) : ℕ :=
  if 2 * v.card < k ∧ i ∈ v then 1 else 0

private def majority (X : J → Finset H) (j : J) : Bool :=
  decide (Fintype.card H < 2 * (X j).card)

omit [Fintype J] in
private theorem rowScore_pair (X : J → Finset H)
    (he : Fintype.card H % 2 = 0) (i : H) (j : J)
    (hneq : (X j).card ≠ Fintype.card H / 2) :
    rowScore (Fintype.card H) i (X j) +
      rowScore (Fintype.card H) i (univ \ X j) =
        if (i ∈ X j ↔ majority X j = false) then 1 else 0 := by
  have hs := split_card (univ : Finset H) (X j)
  simp only [univ_inter, card_univ] at hs
  unfold rowScore majority
  by_cases hlt : Fintype.card H < 2 * (X j).card
  · have hsmall : 2 * (univ \ X j).card < Fintype.card H := by omega
    have hnot : ¬ 2 * (X j).card < Fintype.card H := by omega
    simp [hlt, hsmall, hnot]
  · have hsmall : 2 * (X j).card < Fintype.card H := by omega
    have hnot : ¬ 2 * (univ \ X j).card < Fintype.card H := by omega
    simp [hlt, hsmall, hnot]

omit [Fintype J] in
private theorem majority_cost (X : J → Finset H) (j : J) :
    (∑ i : H, if (i ∈ X j ↔ majority X j = false) then 1 else 0) =
      cost (Fintype.card H) (X j).card := by
  have hs := split_card (univ : Finset H) (X j)
  simp only [univ_inter, card_univ] at hs
  unfold majority cost
  by_cases hlt : Fintype.card H < 2 * (X j).card
  · have hle : Fintype.card H - (X j).card ≤ (X j).card := by omega
    rw [min_eq_right hle]
    simp only [hlt, decide_true, Bool.true_eq_false, iff_false]
    rw [← sum_filter, ← sdiff_eq_filter]
    simp [card_sdiff]
  · have hle : (X j).card ≤ Fintype.card H - (X j).card := by omega
    rw [min_eq_left hle]
    simp [hlt, sum_ite_mem]

private theorem rows_equal (X : J → Finset H)
    (he : Fintype.card H % 2 = 0)
    (hh : ∀ v : Finset H, hist X univ v =
      if v.card % 2 = (Fintype.card H / 2 + 1) % 2 then 1 else 0)
    (i i' : H) : dist X (majority X) i = dist X (majority X) i' := by
  classical
  let k := Fintype.card H
  have hs (u : H) : (∑ v ∈ (univ : Finset H).powerset, hist X univ v * rowScore k u v) =
      dist X (majority X) u := by
    rw [hist_sum X univ (rowScore k u)]
    unfold dist
    apply sum_congr rfl
    intro j _
    simpa only [univ_inter] using rowScore_pair X he u j (no_tie X hh j)
  rw [← hs i, ← hs i']
  let e : H ≃ H := Equiv.swap i i'
  have hei : e i = i' := Equiv.swap_apply_left i i'
  refine sum_bij' (fun v _ => v.map e.toEmbedding)
    (fun v _ => v.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro v _
    ext x
    simp only [mem_map]
    constructor
    · rintro ⟨b, ⟨a, ha, rfl⟩, hx⟩
      exact (e.symm_apply_apply a ▸ hx) ▸ ha
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  · intro v _
    ext x
    simp only [mem_map]
    constructor
    · rintro ⟨b, ⟨a, ha, rfl⟩, hx⟩
      exact (e.apply_symm_apply a ▸ hx) ▸ ha
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  · intro v _
    have hm : i' ∈ v.map e.toEmbedding ↔ i ∈ v := by
      rw [← hei, mem_map]
      constructor
      · rintro ⟨b, hb, hEq⟩
        exact e.injective hEq ▸ hb
      · intro hi
        exact ⟨i, hi, rfl⟩
    simp only [hh, rowScore, card_map, hm]

theorem light_center (X : J → Finset H) (h : 2 ≤ Fintype.card H)
    (he : Fintype.card H % 2 = 0)
    (hh : ∀ v : Finset H, hist X univ v =
      if v.card % 2 = (Fintype.card H / 2 + 1) % 2 then 1 else 0) :
    Cover X univ (a (Fintype.card H)) ∧
      weight (Fintype.card H) (Fintype.card H / 2 + 1) =
        2 * Fintype.card H * a (Fintype.card H) := by
  let k := Fintype.card H
  have hw : weight k (k / 2 + 1) = 2 * ∑ i : H, dist X (majority X) i := calc
    weight k (k / 2 + 1) =
        ∑ v ∈ (univ : Finset H).powerset, if v.card%2 = (k / 2 + 1)%2 then cost k v.card else 0 := by
      simpa only [card_univ, weight, k] using (layer_sum (univ : Finset H)
        (fun j => if j%2 = (k / 2 + 1)%2 then cost k j else 0)).symm
    _ = ∑ v ∈ (univ : Finset H).powerset, hist X univ v * cost k v.card := by
      apply sum_congr rfl
      intro v _
      rw [hh]
      split <;> simp
    _ = ∑ j, (cost k (univ ∩ X j).card + cost k (univ \ X j).card) :=
      hist_sum X univ (fun v => cost k v.card)
    _ = 2 * ∑ j, cost k (X j).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simpa only [univ_inter, card_univ] using (show
          cost (univ : Finset H).card (univ ∩ X j).card +
            cost (univ : Finset H).card (univ \ X j).card =
            2 * cost (univ : Finset H).card (univ ∩ X j).card by
        rw [← split_cost, two_mul])
    _ = 2 * ∑ i : H, dist X (majority X) i := by
      congr 1
      unfold dist
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (majority_cost X j).symm
  have hpos : 0 < 2 * k := by dsimp [k]; omega
  have hall (i : H) : weight k (k / 2 + 1) = 2 * k * dist X (majority X) i := by
    have hc := (sum_const_nat (s := (univ : Finset H))
      (m := dist X (majority X) i) (fun x _ => rows_equal X he hh x i))
    rw [hw, hc, card_univ, Nat.mul_assoc]
  have hdist (i : H) : dist X (majority X) i = a k := by
    unfold a
    rw [hall i, Nat.mul_div_cancel_left _ hpos]
  constructor
  · exact ⟨majority X, fun i _ => (hdist i).le⟩
  · have hex : Nonempty H := Fintype.card_pos_iff.mp (by omega)
    have i := Classical.choice hex
    rw [hall i, hdist i]

end P102

