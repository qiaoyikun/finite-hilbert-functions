import FiniteHilbert.OrderCounts
import Mathlib.Data.Fintype.Pi

/-!
# Coordinates on automorphisms of a finite order

An explicit labelling by strings of bits, with composition given by
exclusive or. The empty string describes a rigid order.
-/

noncomputable section
namespace FiniteHilbert.Symmetry

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def Rigid (P : Type*) [PartialOrder P] := ∀ (e : P ≃o P) (x : P), e x = x

theorem rigid_chain (n : ℕ) : Rigid (Fin n) := by
  intro e x
  rw [Subsingleton.elim e (OrderIso.refl _)]
  rfl

abbrev Bits (j : ℕ) := Fin j → Bool

def combine {j : ℕ} (s t : Bits j) : Bits j := fun i ↦ xor (s i) (t i)

structure Model (P : Type*) [PartialOrder P] (j : ℕ) where
  action : Bits j ≃ (P ≃o P)
  comp : ∀ s t x, action (combine s t) x = action t (action s x)

variable {j : ℕ}

def Rigid.model (h : Rigid P) : Model P 0 where
  action :=
    { toFun := fun _ ↦ OrderIso.refl _
      invFun := fun _ _ ↦ false
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun e ↦ OrderIso.ext (funext fun x ↦ (h e x).symm) }
  comp := fun _ _ _ ↦ rfl

def conjugate (f : P ≃o Q) : (P ≃o P) ≃ (Q ≃o Q) where
  toFun e := (f.symm.trans e).trans f
  invFun e := (f.trans e).trans f.symm
  left_inv e := OrderIso.ext (funext fun x ↦ by simp)
  right_inv e := OrderIso.ext (funext fun x ↦ by simp)

def Model.map (m : Model P j) (f : P ≃o Q) : Model Q j where
  action := m.action.trans (conjugate f)
  comp s t x := by simp [conjugate,m.comp]

theorem Model.size (m : Model P j) : Nat.card (P ≃o P) = 2^j := by
  rw [← Nat.card_congr m.action,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
  rfl

theorem Model.involution (m : Model P j) (e : P ≃o P) (x : P) : e (e x) = x := by
  obtain ⟨s,rfl⟩ := m.action.surjective e
  obtain ⟨t,ht⟩ := m.action.surjective (OrderIso.refl P)
  have he : combine s s = combine t t := by funext i; simp [combine]
  rw [← m.comp,he,m.comp,ht]
  rfl

theorem Model.commute (m : Model P j) (e f : P ≃o P) (x : P) :
    e (f x) = f (e x) := by
  obtain ⟨s,rfl⟩ := m.action.surjective e
  obtain ⟨t,rfl⟩ := m.action.surjective f
  have he : combine t s = combine s t := by funext i; exact Bool.xor_comm _ _
  rw [← m.comp,← m.comp,he]

def isoEquiv (f : P ≃o Q) : (P ≃o P) ≃ (P ≃o Q) where
  toFun e := e.trans f
  invFun e := e.trans f.symm
  left_inv e := OrderIso.ext (funext fun x ↦ by simp)
  right_inv e := OrderIso.ext (funext fun x ↦ by simp)

theorem Model.number (m : Model P j) (f : P ≃o Q) : Nat.card (P ≃o Q) = 2^j :=
  (Nat.card_congr (isoEquiv f)).symm.trans m.size

end FiniteHilbert.Symmetry
