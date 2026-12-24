module

public import Theorem

@[expose] public section

/-! Bridge to the unrestricted finite action dictionaries of §4.
Independent of the proof of Theorem 1; no restriction on menu size. -/
namespace P102
open Finset

variable {H J A : Type} [DecidableEq H] [Fintype J]

def row (X : J → Finset H) (i : H) (j : J) : Bool := decide (i ∈ X j)

theorem dist_hamming (X : J → Finset H) (c : J → Bool) (i : H) :
    dist X c i = ∑ j, if row X i j ≠ c j then 1 else 0 := by
  refine sum_congr rfl fun j _ => ?_
  cases c j <;> by_cases h : i ∈ X j <;> simp [row, h]

theorem row_center (X : J → Finset H) (i : H) (q : ℕ) :
    dist X (row X i) i ≤ q := by simp [dist_hamming]

/-- A possibly observation-dependent and budget-dependent deterministic choice. -/
def Solves (X : J → Finset H) (q : ℕ) (D : H → A → Prop) : Prop :=
  ∃ f : (J → Bool) → A, ∀ i y, dist X y i ≤ q → D i (f y)

def Transfers (X Y : J → Finset H) (q : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (D : H → A → Prop),
    (∀ i, ∃ u, D i u) → Solves X q D → Solves Y q D

variable {X Y : J → Finset H} {q : ℕ}

/-- A single menu family (admissible words of X) detects the reverse
inclusion. Transfer is in the direction opposite to inclusion. -/
theorem transfers_iff [Fintype H] :
    Transfers X Y q ↔ ∀ S, Cover Y S q → Cover X S q := by
  classical
  constructor
  · intro ht S hy
    let D : H → (J → Bool) → Prop := fun i y => dist X y i ≤ q
    have hD : ∀ i, ∃ u, D i u := fun i => ⟨row X i, row_center X i q⟩
    have hs : Solves X q D := ⟨id, fun _ _ h => h⟩
    obtain ⟨f,hf⟩ := ht (J → Bool) D hD hs
    obtain ⟨y,hy⟩ := hy
    exact ⟨f y, fun i hi => hf i y (hy i hi)⟩
  · intro hin A _ _ D _ hs
    obtain ⟨f,hf⟩ := hs
    have ex (y : J → Bool) : ∃ x, ∀ i, dist Y y i ≤ q → dist X x i ≤ q := by
      let S := univ.filter fun i => dist Y y i ≤ q
      have hY : Cover Y S q := ⟨y, fun i hi => (mem_filter.mp hi).2⟩
      obtain ⟨x,hx⟩ := hin S hY
      exact ⟨x, fun i hi => hx i (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩
    choose g hg using ex
    exact ⟨fun y => f (g y), fun i y h => hf i (g y) (hg y i h)⟩

def DecisionSufficient (d t r : ℕ) : Prop :=
  ∀ (H J : Type) [DecidableEq H] [Fintype H] [Nonempty H] [Fintype J],
    Fintype.card J = d → ∀ X Y : J → Finset H, Local X Y r →
      ∀ q ≤ t, Transfers X Y q ∧ Transfers Y X q

theorem decision_equiv (d t r : ℕ) :
    DecisionSufficient d t r ↔ Sufficient d t r := by
  constructor
  · intro h H J _ _ _ _ hw X Y hl q hq S
    have ht := h H J hw X Y hl q hq
    exact ⟨transfers_iff.mp ht.2 S, transfers_iff.mp ht.1 S⟩
  · intro h H J _ _ _ _ hw X Y hl q hq
    have hxy := h H J hw X Y hl q hq
    exact ⟨transfers_iff.mpr (fun S => (hxy S).mpr),
      transfers_iff.mpr (fun S => (hxy S).mp)⟩

theorem decision_threshold (d t : ℕ) (hd : 1 ≤ d) :
    IsLeast {r | DecisionSufficient d t r} (L d t) := by
  have hs := (theorem1 d t hd).2
  exact ⟨(decision_equiv d t _).mpr hs.1, fun r hr => hs.2 ((decision_equiv d t r).mp hr)⟩

end P102
