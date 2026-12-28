import FiniteHilbert.ConjugateLaw
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Semilinear equivalences and images of ideals under scalar extension
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (e : A ≃+* B) (hc : ∀ c, e (algebraMap ℂ A c) = algebraMap ℂ B (σ c))

include hc

def asSemilinear : A ≃ₛₗ[(σ : ℂ →+* ℂ)] B where
  __ := e.toEquiv
  map_add' := e.map_add
  map_smul' c x := by
    change e (c • x) = σ c • e x
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,hc]

theorem quotient_scalar {I : Ideal A} {J : Ideal B} (h : J = Ideal.map e.toRingHom I) (c : ℂ) :
    Ideal.quotientEquiv I J e h (algebraMap ℂ (A ⧸ I) c) = algebraMap ℂ (B ⧸ J) (σ c) := by
  rw [← Ideal.Quotient.mk_algebraMap,Ideal.quotientEquiv_mk,hc,Ideal.Quotient.mk_algebraMap]

theorem map_restrict (P : Ideal A) :
    Submodule.map (asSemilinear σ e hc).toLinearMap (P.restrictScalars ℂ) =
      (Ideal.map e.toRingHom P).restrictScalars ℂ := by
  ext y
  exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).symm

omit hc [Algebra ℂ A] [Algebra ℂ B] in
theorem quotient_map (I : Ideal A) (J : Ideal B) (h : J = Ideal.map e.toRingHom I)
    (P : Ideal A) :
    Ideal.map (Ideal.quotientEquiv I J e h).toRingHom (Ideal.map (Ideal.Quotient.mk I) P) =
      Ideal.map (Ideal.Quotient.mk J) (Ideal.map e.toRingHom P) := by
  rw [Ideal.map_map,Ideal.map_map]
  have he : (Ideal.quotientEquiv I J e h).toRingHom.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp e.toRingHom := by
    ext x
    exact Ideal.quotientEquiv_mk I J e h x
  rw [he]

omit hc [Algebra ℂ A] [Algebra ℂ B] in
theorem mem_map_equiv {I : Ideal A} {x : A} :
    e x ∈ Ideal.map e.toRingHom I ↔ x ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨y,hy,he⟩ ↦ (e.injective he) ▸ hy, fun hx ↦ ⟨x,hx,rfl⟩⟩

end FiniteHilbert.Presentation
