module

public import Basic

@[expose] public section

namespace P102
open Finset

variable {H J : Type} [DecidableEq H]
variable {X Y : J → Finset H} {S T : Finset H}

private theorem pair_flip {A B S : Finset H} (h : S ∩ A = S \ B) :
    S \ A = S ∩ B := by
  ext i
  have hh := congrArg (fun v : Finset H => i ∈ v) h
  simp only [mem_inter, mem_sdiff] at hh ⊢
  tauto

theorem iso_symm (h : Iso X Y S) : Iso Y X S := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun j => ?_⟩
  rcases he (e.symm j) with h | h <;> rw [e.apply_symm_apply] at h
  · exact Or.inl h.symm
  · exact Or.inr (pair_flip h).symm

theorem iso_mono (h : Iso X Y S) (hs : T ⊆ S) : Iso X Y T := by
  rcases h with ⟨e, he⟩
  refine ⟨e, fun j => ?_⟩
  rcases he j with h | h
  · left
    ext i
    have hh := congrArg (fun v : Finset H => i ∈ v) h
    simp only [mem_inter] at hh ⊢
    exact ⟨fun p => ⟨p.1, ((Iff.of_eq hh).mp ⟨hs p.1, p.2⟩).2⟩,
      fun p => ⟨p.1, ((Iff.of_eq hh).mpr ⟨hs p.1, p.2⟩).2⟩⟩
  · right
    ext i
    have hh := congrArg (fun v : Finset H => i ∈ v) h
    simp only [mem_inter, mem_sdiff] at hh ⊢
    exact ⟨fun p => ⟨p.1, ((Iff.of_eq hh).mp ⟨hs p.1, p.2⟩).2⟩,
      fun p => ⟨p.1, ((Iff.of_eq hh).mpr ⟨hs p.1, p.2⟩).2⟩⟩

variable [Fintype J]

private theorem cover_map (h : Iso X Y S) (q : ℕ) : Cover X S q → Cover Y S q := by
  rcases h with ⟨e, he⟩
  rintro ⟨c, hc⟩
  let f (j : J) := if S ∩ X (e.symm j) = S ∩ Y j then c (e.symm j)
    else !(c (e.symm j))
  refine ⟨f, fun i hi => ?_⟩
  have hh : dist X c i = dist Y f i := by
    unfold dist
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [f, e.symm_apply_apply]
    by_cases hj : S ∩ X j = S ∩ Y (e j)
    · simp only [hj, if_true]
      have hmem := congrArg (fun v : Finset H => i ∈ v) hj
      simp [hi] at hmem
      simp [hmem]
    · simp only [hj, if_false]
      have hmem := congrArg (fun v : Finset H => i ∈ v) ((he j).resolve_left hj)
      simp [hi] at hmem
      cases c j <;> simp [hmem]
  rw [←hh]
  exact hc i hi

theorem iso_cover (h : Iso X Y S) (q : ℕ) : Cover X S q ↔ Cover Y S q :=
  ⟨cover_map h q, cover_map (iso_symm h) q⟩

private def canon (i : H) (S A : Finset H) : Finset H :=
  if i ∈ A then S \ A else S ∩ A

private theorem canon_card (A : J → Finset H) {i : H} (hi : i ∈ S)
    {v : Finset H} (hv : i ∉ v) :
    Fintype.card {j // canon i S (A j) = v} = hist A S v := by
  classical
  rw [Fintype.card_subtype]
  unfold hist
  rw [← Nat.cast_id (#{j : J | canon i S (A j) = v}), ← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : i ∈ A j
  · have hne : S ∩ A j ≠ v := fun h => hv (h ▸ mem_inter.mpr ⟨hi, hj⟩)
    simp [canon, hj, hne]
  · have hne : S \ A j ≠ v := fun h => hv (h ▸ mem_sdiff.mpr ⟨hi, hj⟩)
    simp [canon, hj, hne]

theorem iso_iff : Iso X Y S ↔ ∀ v ⊆ S, hist X S v = hist Y S v := by
  constructor
  · rintro ⟨e, he⟩ v _
    unfold hist
    refine Fintype.sum_equiv e _ _ fun j => ?_
    rcases he j with h | h
    · have hh : S \ X j = S \ Y (e j) := by
        ext i
        have hh := congrArg (fun u : Finset H => i ∈ u) h
        simp only [mem_inter, mem_sdiff] at hh ⊢
        tauto
      rw [h, hh]
    · rw [h, pair_flip h, Nat.add_comm]
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨Equiv.refl J, fun j => Or.inl (by simp)⟩
    classical
    have fiber_card (v : Finset H) :
        Fintype.card {j // canon i S (X j) = v} =
          Fintype.card {j // canon i S (Y j) = v} := by
      by_cases hv : i ∈ v
      · have emptyFiber (Z : J → Finset H) :
            IsEmpty {j // canon i S (Z j) = v} := ⟨fun ⟨j, hj⟩ => by
              have := hj.symm ▸ hv
              by_cases hmem : i ∈ Z j <;> simp [canon, hmem] at this⟩
        let := emptyFiber X
        let := emptyFiber Y
        simp
      by_cases hs : v ⊆ S
      · rw [canon_card X hi hv, canon_card Y hi hv, h _ hs]
      · have emptyFiber (Z : J → Finset H) :
            IsEmpty {j // canon i S (Z j) = v} := ⟨fun ⟨j, hj⟩ => hs (by
              rw [← hj]
              by_cases hmem : i ∈ Z j <;> simp [canon, hmem])⟩
        let := emptyFiber X
        let := emptyFiber Y
        simp
    let E (v : Finset H) : {j // canon i S (X j) = v} ≃ {j // canon i S (Y j) = v} :=
      Fintype.equivOfCardEq (fiber_card v)
    refine ⟨Equiv.ofFiberEquiv E, fun j => ?_⟩
    let k := Equiv.ofFiberEquiv E j
    have hh : canon i S (Y k) = canon i S (X j) := Equiv.ofFiberEquiv_map E j
    change S ∩ X j = S ∩ Y k ∨ S ∩ X j = S \ Y k
    by_cases hx : i ∈ X j <;> by_cases hy : i ∈ Y k <;> simp [canon, hx, hy] at hh
    · left
      ext z
      have hz := congrArg (fun u : Finset H => z ∈ u) hh
      simp only [mem_inter, mem_sdiff] at hz ⊢
      tauto
    · exact Or.inr (pair_flip hh).symm
    · exact Or.inr hh.symm
    · exact Or.inl hh.symm

end P102
