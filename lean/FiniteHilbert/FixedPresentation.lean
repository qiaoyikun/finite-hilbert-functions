import FiniteHilbert.ConjugateIdeal
import FiniteHilbert.ComplexAut

/-!
# A presentation fixed over a subfield

The same ideal is required to work for every coefficient automorphism.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def StableOver (k : Subfield ℂ) (p : Space H) :=
  ∀ τ, Fixes k ∅ τ → twistPoint τ p = p

theorem point_fixed_iff (p : Space H) :
    twistPoint σ p = p ↔ ∀ x, truncAut σ H x ∈ p.J ↔ x ∈ p.J := by
  constructor
  · intro h x
    have e : truncAut σ H x ∈ (twistPoint σ p).J ↔ x ∈ p.J := mem_transport σ p.J x
    rwa [h] at e
  intro h
  apply Space.ext
  apply Ideal.ext
  intro y
  obtain ⟨x,rfl⟩ := (truncAut σ H).surjective y
  exact (mem_transport σ p.J x).trans (h x).symm

theorem commutes_of_variables {A : Type} [CommRing A] [Algebra ℂ A]
    (π : Trunc H →ₐ[ℂ] A) (e : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A)
    (hm : ∀ a b, e (a*b) = e a * e b)
    (hv : ∀ i, e (π (truncVar H i)) = π (truncVar H i)) (x : Trunc H) :
    e (π x) = π (truncAut σ H x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change e (π (algebraMap ℂ (Trunc H) c)) = π (truncAut σ H (algebraMap ℂ (Trunc H) c))
    rw [truncAut_scalar,π.commutes,π.commutes]
    let E : A ≃+* A := ⟨e.toEquiv,hm,e.map_add⟩
    rw [Algebra.algebraMap_eq_smul_one,LinearEquiv.map_smulₛₗ,show e 1 = 1 from E.map_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul]
    change e (π (_ * truncVar H i)) = π (truncAut σ H (_ * truncVar H i))
    rw [map_mul,hm,hp,hv,map_mul,truncAut_var,map_mul]

theorem point_fixed_of_generators {A : Type} [CommRing A] [Algebra ℂ A] {p : Space H}
    (π : Trunc H →ₐ[ℂ] A) (hp : p.J = RingHom.ker π)
    (e : A ≃ₛₗ[(σ : ℂ →+* ℂ)] A) (hm : ∀ a b, e (a*b) = e a * e b)
    (hv : ∀ i, e (π (truncVar H i)) = π (truncVar H i)) :
    twistPoint σ p = p := by
  rw [point_fixed_iff]
  intro x
  rw [hp,RingHom.mem_ker,RingHom.mem_ker,← commutes_of_variables σ π e hm hv]
  exact map_eq_zero_iff _ e.injective

end FiniteHilbert.Presentation
