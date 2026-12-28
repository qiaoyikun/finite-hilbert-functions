import FiniteHilbert.ComplexAut
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Extending algebraic embeddings to automorphisms of ℂ

First lift inside the relative algebraic closure. Its automorphisms
extend through a transcendence basis to the whole field.
-/

noncomputable section
namespace FiniteHilbert.Parameters

theorem lift_embedding {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {E : IntermediateField K L} [Algebra.IsAlgebraic K E]
    (φ : E →ₐ[K] L) :
    ∃ e : (algebraicClosure K L) ≃ₐ[K] (algebraicClosure K L),
      ∀ x : E, ∃ y : algebraicClosure K L, (y : L) = x ∧ (e y : L) = φ x := by
  let A := algebraicClosure K L
  have h : E ≤ A := by
    intro x hx
    let y : E := ⟨x,hx⟩
    have hy : IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic y
    have hz : IsAlgebraic K x := hy.algHom E.val
    exact mem_algebraicClosure_iff.mpr hz
  letI : Algebra E A := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  let f : E →ₐ[K] A := φ.codRestrict A.toSubalgebra fun x ↦
    mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom φ (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x))
  let g := f.liftNormal A
  let e := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  refine ⟨e,fun x ↦ ⟨algebraMap E A x,rfl,?_⟩⟩
  have hx : e (algebraMap E A x) = f x := (f.liftNormal_commutes A x).trans (by rfl)
  rw [hx]
  rfl

variable {k : Subfield ℂ}

theorem extend_embedding {E : IntermediateField k ℂ} [Algebra.IsAlgebraic k E]
    (φ : E →ₐ[k] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, Fixes k ∅ σ ∧ ∀ x : E, σ x = φ x := by
  let A := algebraicClosure k ℂ
  obtain ⟨e,he⟩ := lift_embedding φ
  obtain ⟨σ,hσ⟩ := extend_coefficients e.toRingEquiv
  refine ⟨σ,⟨fun x hx ↦ ?_,fun _ hx ↦ hx.elim⟩,fun x ↦ ?_⟩
  · have hx' := hσ (algebraMap k A ⟨x,hx⟩)
    change σ x = algebraMap A ℂ (e (algebraMap k A ⟨x,hx⟩)) at hx'
    rw [e.commutes] at hx'
    exact hx'
  obtain ⟨y,hy,hye⟩ := he x
  exact (congrArg σ hy.symm).trans ((hσ y).trans hye)

end FiniteHilbert.Parameters
