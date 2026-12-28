import FiniteHilbert.UniqueScalarResidual
import FiniteHilbert.KroneckerModuliField

/-! Scalar and empty residuals give absolutely fixed classes. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)

theorem Presents.regular (h : Presents L H x) : ¬ SingularPencil.Singular H :=
  (presents_iff.mp ⟨x,h⟩).2.1

theorem Presents.size (h : Presents L H x) : n = r + blockSize L :=
  (presents_iff.mp ⟨x,h⟩).1

theorem Presents.output (h : Presents L H x) :
    (∃ k ∈ L, 0 < k) ∨ Function.Surjective H :=
  (presents_iff.mp ⟨x,h⟩).2.2

theorem Presents.fixed (h : Presents L H x) (hs : ¬ Function.Surjective H)
    (σ : ℂ ≃+* ℂ) : twistOrder σ _ x = x :=
  (h.stabilizer σ).mpr (dependent_equivalent (mt (twist_singular σ _).mp h.regular)
    h.regular (mt (twist_surjective σ _).mp hs) hs)

theorem Presents.moduli_of_dependent (h : Presents L H x) (hs : ¬ Function.Surjective H) :
    moduliField K x = K := by
  refine le_antisymm (fun z hz ↦ fixed_iff_mem.mp fun σ hσ ↦ ?_) (base_le_moduliField K x)
  exact mem_moduliField.mp hz σ hσ (h.fixed hs σ)

theorem Presents.field_of_dependent (h : Presents L H x) (hs : ¬ Function.Surjective H) :
    classField K x = fieldOf K ∅ := by
  rw [classField_moduliField,h.moduli_of_dependent K hs]

theorem Presents.zero (h : Presents L H x) (hs : ¬ Function.Surjective H) :
    count K x = 0 := by
  apply classOrbit_finite_iff.mp
  refine (Set.finite_singleton x).subset ?_
  rintro _ ⟨σ,_,rfl⟩
  exact h.fixed hs σ

end FiniteHilbert.Segre.Kronecker
