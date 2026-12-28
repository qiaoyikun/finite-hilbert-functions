import FiniteHilbert.TrackedRoots
import Mathlib.Algebra.Polynomial.BigOperators

/-! The universal monic product for a single row. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {α R S : Type*} [CommRing R] [CommRing S] {L : Blocks α}

def rowPoly (L : Blocks α) (w : α → R) : R[X] :=
  (L.map fun z ↦ (Polynomial.X - Polynomial.C (w z.1))^z.2).prod

@[simp] theorem row_nil (w : α → R) : rowPoly [] w = 1 := rfl

@[simp] theorem row_cons (a : α) (m : ℕ) (L : Blocks α) (w : α → R) :
    rowPoly ((a,m)::L) w = (Polynomial.X - Polynomial.C (w a))^m * rowPoly L w := rfl

theorem row_monic (L : Blocks α) (w : α → R) : (rowPoly L w).Monic := by
  induction L with
  | nil => exact monic_one
  | cons z L ih => exact ((monic_X_sub_C (w z.1)).pow z.2).mul ih

theorem row_degree [Nontrivial R] (L : Blocks α) (w : α → R) :
    (rowPoly L w).natDegree = size L := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    rw [row_cons,Monic.natDegree_mul ((monic_X_sub_C _).pow m) (row_monic L w),
      (monic_X_sub_C _).natDegree_pow,natDegree_X_sub_C,mul_one,ih,size_cons]

theorem row_map (L : Blocks α) (w : α → R) (f : R →+* S) :
    (rowPoly L w).map f = rowPoly L (f ∘ w) := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    simp [ih]

theorem row_relabel (L : Blocks α) (w : α → R) :
    rowPoly (relabel L w) id = rowPoly L w := by
  simp [rowPoly,relabel,Function.comp_def]

end FiniteHilbert.Segre.Collision
