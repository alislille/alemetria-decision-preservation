module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Decision Preservation, Theorem 1. A table is stored by columns: X j is the set of
named histories whose j-th bit is 1. There is no injectivity assumption.
Every finite coordinate type has a width; its ordering is immaterial.
-/
namespace P102
open Finset

def cost (k j : ℕ) : ℕ := min j (k - j)
def weight (k s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k+1), k.choose j * (if j%2 = s%2 then cost k j else 0)
def a (k : ℕ) : ℕ := weight k (k/2+1) / (2*k)
def Eligible (d t k : ℕ) : Prop :=
  2 ≤ k ∧ k % 2 = 0 ∧ 2^(k-2) ≤ d ∧ a k ≤ t

variable {H J : Type} [DecidableEq H]

/-- One coordinate permutation, with one optional flip per column on S. -/
def Iso (X Y : J → Finset H) (S : Finset H) : Prop :=
  ∃ e : J ≃ J, ∀ j, S ∩ X j = S ∩ Y (e j) ∨ S ∩ X j = S \ Y (e j)

def Local (X Y : J → Finset H) (r : ℕ) : Prop :=
  ∀ S : Finset H, S.card ≤ r → Iso X Y S

variable [Fintype J]

/-- Hamming distance to the observation c. When c j is false,
a discrepancy is exactly a 1 in column j; otherwise it is a 0. -/
def dist (X : J → Finset H) (c : J → Bool) (i : H) : ℕ :=
  ∑ j, if (i ∈ X j ↔ c j = false) then 1 else 0

/-- Membership of S in the family N_q(X), including the empty group. -/
def Cover (X : J → Finset H) (S : Finset H) (q : ℕ) : Prop :=
  ∃ c : J → Bool, ∀ i ∈ S, dist X c i ≤ q

/-- The two polarities of each column are counted separately. -/
def hist (X : J → Finset H) (S v : Finset H) : ℕ :=
  ∑ j, ((if S ∩ X j = v then 1 else 0) + (if S \ X j = v then 1 else 0))

def Sufficient (d t r : ℕ) : Prop :=
  ∀ (H J : Type) [DecidableEq H] [Fintype H] [Nonempty H] [Fintype J],
    Fintype.card J = d → ∀ X Y : J → Finset H, Local X Y r →
      ∀ q ≤ t, ∀ S : Finset H, Cover X S q ↔ Cover Y S q

end P102


namespace P102
open Finset
variable {k r d t : ℕ}


theorem light_exact (h : 2 ≤ k) (he : k % 2 = 0) :
    weight k (k/2+1) = 2*k*a k := by sorry
theorem sharp_witness (hk : Eligible d t k) (hr : r < k) :
    ∃ X Y : (Fin (2^(k-2)) ⊕ Fin (d - 2^(k-2))) → Finset (Fin k),
      Local X Y r ∧ Cover X univ (a k) ∧ ¬ Cover Y univ (a k) := by sorry
end P102



namespace P102
open Finset

instance eligibleDecidablePred (d t : ℕ) : DecidablePred (Eligible d t) := fun k => by
  unfold Eligible
  infer_instance

def candidates (d t : ℕ) : Finset ℕ :=
  (range (d+2)).filter (Eligible d t)


def L (d t : ℕ) : ℕ :=
  if h : (candidates d t).Nonempty then (candidates d t).max' h else 0

variable {d t r k : ℕ}

theorem sufficient_iff (hd : 1 ≤ d) : Sufficient d t r ↔ L d t ≤ r := by sorry
theorem theorem1 (d t : ℕ) (hd : 1 ≤ d) :
    IsGreatest {k | Eligible d t k} (L d t) ∧
    IsLeast {r | Sufficient d t r} (L d t) := by sorry
theorem exact_threshold (d t r : ℕ) (hd : 1 ≤ d) :
    IsLeast {n | Sufficient d t n} r ↔ r = L d t := by sorry
end P102



namespace P102
open Finset

variable {H J A : Type} [DecidableEq H] [Fintype J]

def row (X : J → Finset H) (i : H) (j : J) : Bool := decide (i ∈ X j)

def Solves (X : J → Finset H) (q : ℕ) (D : H → A → Prop) : Prop :=
  ∃ f : (J → Bool) → A, ∀ i y, dist X y i ≤ q → D i (f y)

def Transfers (X Y : J → Finset H) (q : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (D : H → A → Prop),
    (∀ i, ∃ u, D i u) → Solves X q D → Solves Y q D

variable {X Y : J → Finset H} {q : ℕ}


theorem transfers_iff [Fintype H] :
    Transfers X Y q ↔ ∀ S, Cover Y S q → Cover X S q := by sorry
def DecisionSufficient (d t r : ℕ) : Prop :=
  ∀ (H J : Type) [DecidableEq H] [Fintype H] [Nonempty H] [Fintype J],
    Fintype.card J = d → ∀ X Y : J → Finset H, Local X Y r →
      ∀ q ≤ t, Transfers X Y q ∧ Transfers Y X q

theorem decision_equiv (d t r : ℕ) :
    DecisionSufficient d t r ↔ Sufficient d t r := by sorry
theorem decision_threshold (d t : ℕ) (hd : 1 ≤ d) :
    IsLeast {r | DecisionSufficient d t r} (L d t) := by sorry
end P102
