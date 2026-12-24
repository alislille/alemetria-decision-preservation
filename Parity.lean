module

public import Mass
public import Layers
public import Isometry

@[expose] public section

/-!
Minimal non-isometry forces a parity kernel.  We count *both* polarities;
this makes the deletion identity valid even for one row and its empty trace.
-/
namespace P102
open Finset
variable {H J : Type} [DecidableEq H] [Fintype J]
variable {S v : Finset H} {i : H} {X Y : J → Finset H}

private theorem erase_indicator (x : Finset H) (hv : i ∉ v) :
    (if x.erase i = v then 1 else 0 : ℕ) =
      (if x = v then 1 else 0) + (if x = insert i v then 1 else 0) := by
  by_cases hi : i ∈ x
  · have hne : x ≠ v := fun e => hv (e ▸ hi)
    have he : x.erase i = v ↔ x = insert i v := by
      constructor
      · intro h
        rw [← h, insert_erase hi]
      · intro h
        rw [h, erase_insert hv]
    simp [he, hne]
  · have hne : x ≠ insert i v := fun e => hi (e.symm ▸ mem_insert_self i v)
    simp [erase_eq_of_notMem hi, hne]

theorem hist_erase (X : J → Finset H) (S : Finset H) (hv : i ∉ v) :
    hist X (S.erase i) v = hist X S v + hist X S (insert i v) := by
  unfold hist
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e₁ : S.erase i ∩ X j = (S ∩ X j).erase i := by ext; simp
  have e₂ : S.erase i \ X j = (S \ X j).erase i := by ext; simp [and_assoc]
  rw [e₁, e₂, erase_indicator _ hv, erase_indicator _ hv]
  exact Nat.add_add_add_comm _ _ _ _

theorem hist_extremes (X : J → Finset H) (S : Finset H) :
    hist X S S = hist X S ∅ := by
  refine sum_congr rfl fun j _ => ?_
  have e₁ : S ∩ X j = S ↔ S \ X j = ∅ := by
    simp [Finset.inter_eq_left, Finset.sdiff_eq_empty_iff_subset]
  have e₂ : S \ X j = S ↔ S ∩ X j = ∅ := by
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hs,hx⟩ := mem_inter.mp hz
      exact (mem_sdiff.mp (show z ∈ S \ X j by rw [h]; exact hs)).2 hx
    · intro h
      ext z
      simp only [mem_sdiff]
      exact ⟨And.left, fun hs => ⟨hs, fun hx =>
        notMem_empty z (h ▸ mem_inter.mpr ⟨hs,hx⟩)⟩⟩
  rw [if_congr e₁ rfl rfl, if_congr e₂ rfl rfl, add_comm]

def diff (X Y : J → Finset H) (S v : Finset H) : ℤ :=
  (hist X S v : ℤ) - hist Y S v

/-- Every single-row deletion has matching types. Flipping one bit
then reverses the sign of the difference of multiplicities. -/
theorem alternating (hd : ∀ i ∈ S, Iso X Y (S.erase i)) (hv : v ⊆ S) :
    diff X Y S v = if v.card%2 = 0 then diff X Y S ∅ else -diff X Y S ∅ := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    obtain ⟨his,hv'⟩ := insert_subset_iff.mp hv
    have hs : v ⊆ S.erase i := fun j hj =>
      mem_erase.mpr ⟨fun e => hi (e ▸ hj), hv' hj⟩
    have he := iso_iff.mp (hd i his) v hs
    rw [hist_erase X S hi, hist_erase Y S hi] at he
    have he' : diff X Y S (insert i v) = -diff X Y S v := by unfold diff; omega
    rw [he', ih hv', card_insert_of_notMem hi]
    split_ifs <;> omega

/-- Lemma 2, in the one-sided form needed for an arbitrary covered table.
Applying it after swapping the two tables gives the opposite parity. -/
theorem minimal_kernel (hn : ¬ Iso X Y S) (hd : ∀ i ∈ S, Iso X Y (S.erase i)) :
    2 ≤ S.card ∧ S.card%2 = 0 ∧
    ∃ s : ℕ, ∀ v ⊆ S, v.card%2 = s%2 → 1 ≤ hist X S v := by
  have nz : diff X Y S ∅ ≠ 0 := by
    intro hz
    apply hn
    apply iso_iff.mpr
    intro v hv
    have ha := alternating hd hv
    simp [hz] at ha
    unfold diff at ha
    omega
  have top : diff X Y S S = diff X Y S ∅ := by
    unfold diff
    rw [hist_extremes, hist_extremes]
  have he : S.card%2 = 0 := by
    have ha := alternating hd (Finset.Subset.refl S)
    rw [top] at ha
    split_ifs at ha <;> omega
  have hp : S.card ≠ 0 := by
    intro heq
    have hs := card_eq_zero.mp heq
    apply hn
    exact ⟨Equiv.refl J, fun j => Or.inl (by simp [hs])⟩
  refine ⟨by omega, he, ?_⟩
  rcases lt_or_gt_of_ne nz with hneg | hpos
  · refine ⟨1, fun v hv hv' => ?_⟩
    have ha := alternating hd hv
    rw [if_neg (by omega)] at ha
    unfold diff at ha hneg
    omega
  · refine ⟨0, fun v hv hv' => ?_⟩
    have ha := alternating hd hv
    rw [if_pos (by omega)] at ha
    unfold diff at ha hpos
    omega

theorem kernel_width (X : J → Finset H) (S : Finset H) (s : ℕ)
    (h : 2 ≤ S.card) (hh : ∀ v ⊆ S, v.card%2 = s%2 → 1 ≤ hist X S v) :
    2^(S.card-2) ≤ Fintype.card J := by
  have hle : (∑ v ∈ S.powerset, if v.card%2 = s%2 then 1 else 0) ≤
      ∑ v ∈ S.powerset, hist X S v := by
    refine sum_le_sum fun v hv => ?_
    split_ifs with hp
    · exact hh v (mem_powerset.mp hv) hp
    · exact Nat.zero_le _
  rw [parity_count S h s, hist_mass] at hle
  omega

end P102
