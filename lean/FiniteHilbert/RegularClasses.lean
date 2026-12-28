import FiniteHilbert.RegularSimilarity
import FiniteHilbert.TensorEquivalence

/-! An isomorphism test for cube-zero local algebras with a nonsingular scalar product. -/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q : ℕ} {A B : Projection n q} {a b : Classes [1,n,q]}

open Congruence

theorem regular_orbit {l : Dual ℂ (Vec q)} (ha : Function.Surjective A)
    (hb : Function.Surjective B) (k : Regular (tensor B) l) :
    law B ∈ lawOrbit (law A) ↔
    ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (h : Regular (tensor A) (w.dualMap l))
      (u : Vec n ≃ₗ[ℂ] Vec n), Intertwines h k u := by
  rw [orbit_congruence ha hb]
  exact exists_congr fun w ↦ simultaneous (tensor_symm A) (tensor_symm B) w k

theorem regular_classes {l : Dual ℂ (Vec q)} (ha : law A ∈ orbit a)
    (hb : law B ∈ orbit b) (k : Regular (tensor B) l) :
    a = b ↔
    ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (h : Regular (tensor A) (w.dualMap l))
      (u : Vec n ≃ₗ[ℂ] Vec n), Intertwines h k u := by
  rw [class_tensor ha hb,← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb)]
  exact regular_orbit (surj_of_orbit ha) (surj_of_orbit hb) k

end FiniteHilbert.SymSq
