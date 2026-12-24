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
P102, Theorem 1.  A table is stored by columns: X j is the set of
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
