module

public import Parity
public import Radius

@[expose] public section

/-! From a compatible group to its isometry; the sufficient order. -/
namespace P102
open Finset

theorem light_min {k : ℕ} (h : 2 ≤ k) (he : k % 2 = 0) (s : ℕ) :
    weight k (k/2+1) ≤ weight k s := by
  by_cases e : s%2 = k/2%2
  · simpa only [weight, e] using (light_lt_heavy h he).le
  · have e' : s%2 = (k/2+1)%2 := by omega
    simp only [weight, e', le_refl]

variable {H J : Type} [DecidableEq H] [Fintype J]
variable {X Y : J → Finset H} {S : Finset H} {d t r q : ℕ}

theorem minimal_eligible (hd : Fintype.card J = d) (hqt : q ≤ t)
    (hn : ¬ Iso X Y S) (hdel : ∀ i ∈ S, Iso X Y (S.erase i))
    (hc : Cover X S q) : Eligible d t S.card := by
  obtain ⟨hk, he, s, hh⟩ := minimal_kernel hn hdel
  refine ⟨hk, he, (kernel_width X S s hk hh).trans hd.le, ?_⟩
  have hw := (light_min hk he s).trans (cover_bound X S s q hc hh)
  exact (Nat.div_le_of_le_mul hw).trans hqt

/-- Stronger intermediate statement: every compatible group itself
admits an isometry, not merely a new center of the required radius. -/
theorem covered_iso (hd : Fintype.card J = d)
    (hr : ∀ k, Eligible d t k → k ≤ r)
    (hl : Local X Y r) (hqt : q ≤ t) (hc : Cover X S q) : Iso X Y S := by
  classical
  by_contra hn
  let B := S.powerset.filter fun T => ¬ Iso X Y T
  have hs : S ∈ B := mem_filter.mpr ⟨mem_powerset_self _, hn⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image B Finset.card ⟨S,hs⟩
  obtain ⟨hts, hne⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hts
  have hdel (i : H) (hi : i ∈ T) : Iso X Y (T.erase i) := by
    by_contra hbad
    have hle := hmin (T.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i T).trans hsub), hbad⟩)
    exact (not_lt_of_ge hle) (card_erase_lt_of_mem hi)
  obtain ⟨c,hc⟩ := hc
  have hcov : Cover X T q := ⟨c, fun i hi => hc i (hsub hi)⟩
  exact hne (hl T (hr _ (minimal_eligible hd hqt hne hdel hcov)))

theorem upper (hr : ∀ k, Eligible d t k → k ≤ r) : Sufficient d t r := by
  intro H J _ _ _ _ hd X Y hl q hqt S
  have hl' : Local Y X r := fun T ht => iso_symm (hl T ht)
  exact ⟨fun hc => (iso_cover (covered_iso hd hr hl hqt hc) q).mp hc,
    fun hc => (iso_cover (covered_iso hd hr hl' hqt hc) q).mp hc⟩

end P102
