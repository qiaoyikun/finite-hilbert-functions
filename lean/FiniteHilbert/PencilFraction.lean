import FiniteHilbert.PencilOperator
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A projective change of parameter needs no separate denominator hypothesis. -/
noncomputable section
open Module FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {K : Type*} [Field K] {a b c d : K}
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {B : U →ₗ[K] U →ₗ[K] Rows K} {C : V →ₗ[K] V →ₗ[K] Rows K}
variable {w : Rows K ≃ₗ[K] Rows K}

variable {T : End K U} {S : End K V} {u : U ≃ₗ[K] V}

structure Fraction (T : End K U) (S : End K V) (u : U ≃ₗ[K] V) (a b c d : K) : Prop where
  det : a*d-b*c ≠ 0
  eqn : ∀ x, u (line T c d x) = S (u (line T a b x))

def ProjectiveSimilarity (T : End K U) (S : End K V) : Prop :=
  ∃ (u : U ≃ₗ[K] V) (a b c d : K), Fraction T S u a b c d

theorem Fraction.injective (f : Fraction T S u a b c d) :
    Function.Injective (line T a b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hy : line T c d x = 0 := by
    apply u.injective
    rw [f.eqn,hx,map_zero,map_zero]
  have he : (a*d-b*c) • x = 0 := calc
    _ = d • line T a b x - b • line T c d x := by
      rw [line_apply,line_apply]
      module
    _ = 0 := by rw [hx,hy,smul_zero,smul_zero,sub_zero]
  exact (smul_eq_zero.mp he).resolve_left f.det

theorem Fraction.regular [FiniteDimensional K U] (h : Regular B first) (hw : Coeff w a b c d)
    (f : Fraction (op h) S u a b c d) : Regular B (w.dualMap first) := by
  rw [regular_iff h,(hw.rows h).1]
  exact ⟨f.injective,LinearMap.injective_iff_surjective.mp f.injective⟩

end FiniteHilbert.RegularPencil
