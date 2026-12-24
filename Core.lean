module

public import Layers
public import Mass

public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace P102
open Finset

private def reps {k : ℕ} (b : Fin k) (s : ℕ) : Finset (Finset (Fin k)) :=
  univ.filter (fun v => b ∉ v ∧ v.card % 2 = s % 2)

private theorem eval_hist {k s : ℕ} (b : Fin k) (he : k % 2 = 0) (v : Finset (Fin k)) :
    hist (fun j : reps b s => j.1) univ v = if v.card % 2 = s % 2 then 1 else 0 := by
  classical
  let C (v : Finset (Fin k)) := univ \ v
  let R := reps b s
  have memR (v : Finset (Fin k)) :
      v ∈ R ↔ b ∉ v ∧ v.card % 2 = s % 2 := by simp [R, reps]
  have memC (v : Finset (Fin k)) (i : Fin k) : i ∈ C v ↔ i ∉ v := by simp [C]
  have cc (v : Finset (Fin k)) : C (C v) = v := by
    ext i; simp only [memC, not_not]
  have cp (v : Finset (Fin k)) : (C v).card % 2 = v.card % 2 := by
    have hv : v.card ≤ k := by
      simpa using Finset.card_le_univ v
    have hc : (C v).card = k - v.card := by simp [C, Finset.card_sdiff]
    omega
  unfold hist
  simp only [univ_inter]
  change (∑ j : R, ((if j.1 = v then 1 else 0) + (if C j.1 = v then 1 else 0))) = _
  by_cases hp : v.card % 2 = s % 2
  · rw [if_pos hp]
    by_cases hb : b ∈ v
    · have hc : C v ∈ R := (memR _).2 ⟨by simp [memC, hb], (cp v).trans hp⟩
      let j₀ : R := ⟨C v, hc⟩
      rw [Finset.sum_eq_single j₀]
      · have hv : C v ≠ v := fun e => ((memC v b).mp (e.symm ▸ hb)) hb
        simp [j₀, hv, cc]
      · intro j _ hj
        have hh := ((memR _).1 j.2).1
        have ne : j.1 ≠ v := fun e => hh (e.symm ▸ hb)
        have nc : C j.1 ≠ v := by
          intro e
          apply hj
          exact Subtype.ext ((cc j.1).symm.trans (congrArg C e))
        simp [ne, nc]
      · simp
    · have hv : v ∈ R := (memR _).2 ⟨hb, hp⟩
      let j₀ : R := ⟨v, hv⟩
      rw [Finset.sum_eq_single j₀]
      · have heq : C v ≠ v := fun e => hb (e ▸ (memC v b).mpr hb)
        simp [j₀, heq]
      · intro j _ hj
        have hnb := ((memR _).1 j.2).1
        have nv : j.1 ≠ v := fun e => hj (Subtype.ext e)
        have nc : C j.1 ≠ v := fun e => hb (e ▸ (memC j.1 b).mpr hnb)
        simp [nv, nc]
      · simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro j _
    have hj := ((memR _).1 j.2).2
    have nv : j.1 ≠ v := fun e => hp (e ▸ hj)
    have nc : C j.1 ≠ v := fun e => hp (e ▸ (cp j.1).trans hj)
    simp [nv, nc]
  
/-- A parity core has one column per complementary pair. The chosen
representatives omit a fixed anchor row. -/
theorem core_exists (k s : ℕ) (h : 2 ≤ k) (he : k % 2 = 0) :
    ∃ X : Fin (2^(k-2)) → Finset (Fin k), ∀ v : Finset (Fin k),
      hist X univ v = if v.card % 2 = s % 2 then 1 else 0 := by
  classical
  let b : Fin k := ⟨0, by omega⟩
  let R := reps b s
  let X₀ : R → Finset (Fin k) := fun j => j.1
  have evalHist (v : Finset (Fin k)) :
      hist X₀ univ v = if v.card % 2 = s % 2 then 1 else 0 := eval_hist b he v
  have mass : (∑ v : Finset (Fin k), hist X₀ univ v) = 2 * Fintype.card R := by
    simpa only [Finset.powerset_univ] using hist_mass X₀ univ
  have total := parity_count (univ : Finset (Fin k)) (by simpa using h) s
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at total
  simp only [evalHist] at mass
  have cr : Fintype.card R = 2^(k-2) := by omega
  let e : Fin (2^(k-2)) ≃ R := (Fintype.equivFinOfCardEq cr).symm
  refine ⟨fun j => X₀ (e j), fun v => ?_⟩
  unfold hist
  rw [Fintype.sum_equiv e _ (fun j => ((if univ ∩ X₀ j = v then 1 else 0) +
      (if univ \ X₀ j = v then 1 else 0))) (fun _ => rfl)]
  exact evalHist v

/-- Padding by constant zero columns preserves local equality and does not
affect the existence of a common center. -/
theorem pad_pair {H J : Type} [DecidableEq H] [Fintype H] [Fintype J]
    (X Y : J → Finset H) (r q p : ℕ) (hl : Local X Y r) (hx : Cover X univ q)
    (hy : ¬ Cover Y univ q) :
    ∃ X' Y' : (J ⊕ Fin p) → Finset H,
      Local X' Y' r ∧ Cover X' univ q ∧ ¬ Cover Y' univ q := by
  let pad (Z : J → Finset H) : J ⊕ Fin p → Finset H := Sum.elim Z (fun _ => ∅)
  refine ⟨pad X, pad Y, ?_, ?_, ?_⟩
  · intro S hs
    obtain ⟨e, he⟩ := hl S hs
    refine ⟨Equiv.sumCongr e (Equiv.refl _), ?_⟩
    intro j
    cases j with
    | inl j => exact he j
    | inr j => exact Or.inl rfl
  · obtain ⟨c, hc⟩ := hx
    refine ⟨Sum.elim c (fun _ => false), ?_⟩
    intro i hi
    specialize hc i hi
    rw [dist, Fintype.sum_sum_type]
    change dist X c i + (∑ j : Fin p, if (i ∈ (∅ : Finset H) ↔ false = false) then 1 else 0) ≤ q
    simpa using hc
  · intro hn
    apply hy
    obtain ⟨c, hc⟩ := hn
    refine ⟨fun j => c (Sum.inl j), ?_⟩
    intro i hi
    specialize hc i hi
    simp only [dist, Fintype.sum_sum_type, pad, Sum.elim_inl, Sum.elim_inr] at hc ⊢
    exact Nat.le_trans (Nat.le_add_right _ _) hc

end P102
