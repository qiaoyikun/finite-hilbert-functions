import FiniteHilbert.ConjugateTruncation
import FiniteHilbert.SemilinearQuotient
import FiniteHilbert.PresentationSpace
import HilbertModality.Truncation

/-!
# Coefficient conjugation preserves the presentation locus
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def transport (J : Ideal (Trunc H)) := Ideal.map (truncAut σ H).toRingHom J

def truncTwist (H : HF) : Trunc H ≃ₛₗ[(σ : ℂ →+* ℂ)] Trunc H :=
  asSemilinear σ _ (truncAut_scalar σ H)

def quotientAut (J : Ideal (Trunc H)) : (Trunc H ⧸ J) ≃+* (Trunc H ⧸ transport σ J) :=
  Ideal.quotientEquiv _ _ (truncAut σ H) rfl

def quotientTwist (J : Ideal (Trunc H)) :
    (Trunc H ⧸ J) ≃ₛₗ[(σ : ℂ →+* ℂ)] (Trunc H ⧸ transport σ J) :=
  asSemilinear σ (quotientAut σ J) (quotient_scalar σ _ (truncAut_scalar σ H) rfl)

theorem mem_transport (J : Ideal (Trunc H)) (x : Trunc H) :
    truncAut σ H x ∈ transport σ J ↔ x ∈ J :=
  mem_map_equiv (truncAut σ H)

theorem quotientTwist_mul (J : Ideal (Trunc H)) (x y : Trunc H ⧸ J) :
    quotientTwist σ J (x*y) = quotientTwist σ J x * quotientTwist σ J y :=
  map_mul (quotientAut σ J) x y

set_option synthInstance.maxHeartbeats 80000 in
theorem quotientTwist_power (J : Ideal (Trunc H)) (n : ℕ) :
    (quotientPower H J n).map (quotientTwist σ J).toLinearMap =
      quotientPower H (transport σ J) n := by
  rw [quotientPower,quotientPower,quotientTwist,map_restrict,quotientAut,
    quotient_map,truncAut_power]

theorem quotientTwist_rank (J : Ideal (Trunc H)) (n : ℕ) :
    finrank ℂ (quotientPower H (transport σ J) n) = finrank ℂ (quotientPower H J n) :=
  letI := finiteDimensional_trunc H
  (semilinear_finrank σ ((quotientTwist σ J).ofSubmodules _ _
    (quotientTwist_power σ J n))).symm

set_option synthInstance.maxHeartbeats 80000 in
def twistPoint (p : Space H) : Space H where
  J := transport σ p.J
  mem := by
    refine ⟨p.mem.1,?_,fun i hi he ↦ ?_⟩
    · exact (Ideal.map_mono (f := (truncAut σ H).toRingHom) p.mem.2.1).trans
        (truncAut_power σ H 2).le
    rw [quotientTwist_rank]
    exact p.mem.2.2 i hi he

end FiniteHilbert.Presentation
