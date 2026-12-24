module

public import Bounds
public import Core

@[expose] public section

/-! Sharpness at one of the budgets, namely q = a_k, with zero padding. -/
namespace P102
open Finset
variable {k r d t : ℕ}

/-- On deleting a row there are two extensions and exactly one has the
prescribed parity. This is independent of which parity was prescribed. -/
theorem core_trace {J : Type} [Fintype J] (X : J → Finset (Fin k)) (s : ℕ)
    (hh : ∀ v, hist X univ v = if v.card % 2 = s % 2 then 1 else 0)
    (i : Fin k) (v : Finset (Fin k)) (hv : v ⊆ univ.erase i) :
    hist X (univ.erase i) v = 1 := by
  have hi : i ∉ v := fun hv' => notMem_erase i univ (hv hv')
  rw [hist_erase X univ hi, hh, hh, card_insert_of_notMem hi]
  split_ifs <;> omega

theorem cores_local {J : Type} [Fintype J] (X Y : J → Finset (Fin k))
    (s s' : ℕ) (hr : r < k)
    (hx : ∀ v, hist X univ v = if v.card % 2 = s % 2 then 1 else 0)
    (hy : ∀ v, hist Y univ v = if v.card % 2 = s' % 2 then 1 else 0) :
    Local X Y r := by
  intro S hs
  have hlt : S.card < (univ : Finset (Fin k)).card := by
    simpa using hs.trans_lt hr
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hsub : S ⊆ univ.erase i := fun j hj =>
    mem_erase.mpr ⟨fun e => hi (e ▸ hj), mem_univ j⟩
  refine iso_mono (iso_iff.mpr ?_) hsub
  intro v hv
  rw [core_trace X s hx i v hv, core_trace Y s' hy i v hv]

/-- No rounding is being smuggled into the threshold: the binomial
numerator for the light parity is exactly divisible by 2k. -/
theorem light_exact (h : 2 ≤ k) (he : k % 2 = 0) :
    weight k (k/2+1) = 2*k*a k := by
  obtain ⟨X,hx⟩ := core_exists k (k/2+1) h he
  have hc := light_center X (by simpa using h) (by simpa using he) (by simpa using hx)
  simpa using hc.2

theorem heavy_excluded {J : Type} [Fintype J] (Y : J → Finset (Fin k))
    (h : 2 ≤ k) (he : k % 2 = 0)
    (hy : ∀ v, hist Y univ v = if v.card % 2 = k/2 % 2 then 1 else 0) :
    ¬ Cover Y univ (a k) := by
  intro hc
  have hw := cover_bound Y univ (k/2) (a k) hc (fun v _ hp => by rw [hy, if_pos hp])
  simp only [card_univ, Fintype.card_fin] at hw
  rw [← light_exact h he] at hw
  exact (not_lt_of_ge hw) (light_lt_heavy h he)

/-- Exhibits k named rows, exactly d coordinates (first core, then padding),
isometries on all subgroups of order ≤ r, and different compatibility
on the entire group at the allowed budget q = a_k. -/
theorem sharp_witness (hk : Eligible d t k) (hr : r < k) :
    ∃ X Y : (Fin (2^(k-2)) ⊕ Fin (d - 2^(k-2))) → Finset (Fin k),
      Local X Y r ∧ Cover X univ (a k) ∧ ¬ Cover Y univ (a k) := by
  obtain ⟨h,he,_,_⟩ := hk
  obtain ⟨X,hx⟩ := core_exists k (k/2+1) h he
  obtain ⟨Y,hy⟩ := core_exists k (k/2) h he
  have hc : Cover X univ (a k) := by
    simpa using (light_center X (by simpa using h) (by simpa using he) (by simpa using hx)).1
  exact pad_pair X Y r (a k) _ (cores_local X Y _ _ hr hx hy) hc (heavy_excluded Y h he hy)

theorem lower (hs : Sufficient d t r) (hk : Eligible d t k) : k ≤ r := by
  by_contra! hr
  obtain ⟨X,Y,hl,hx,hy⟩ := sharp_witness hk hr
  have h := hk.1
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hw : Fintype.card (Fin (2^(k-2)) ⊕ Fin (d - 2^(k-2))) = d := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.add_sub_of_le hk.2.2.1
  exact hy ((hs _ _ hw X Y hl (a k) hk.2.2.2 univ).mp hx)

end P102
