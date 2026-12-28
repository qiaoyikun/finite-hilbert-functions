import FiniteHilbert.ConjugateOrder

/-!
# Field automorphisms act by homeomorphisms of the quotient topology

Transport the coefficients of a principal open along with the law.
No assumption on the number of classes is needed.
-/

noncomputable section
open HilbertModality MvPolynomial FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} (σ : ℂ ≃+* ℂ)

def twistLaw (b : LawSpace H) : LawSpace H :=
  ⟨conjugate σ b.val,conjugate_locus σ b.mem⟩

theorem twistLaw_basic (p : LawPoly (radicalDim H)) :
    twistLaw σ ⁻¹' LawSpace.basic (H := H) p =
      LawSpace.basic (MvPolynomial.map (σ.symm : ℂ →+* ℂ) p) := by
  ext b
  change eval (lawCoordinates (conjugate σ b.val)) p ≠ 0 ↔
    eval (lawCoordinates b.val) (MvPolynomial.map _ p) ≠ 0
  rw [coord_conjugate,← (map_ne_zero_iff σ.symm σ.symm.injective),
    ← RingEquiv.coe_toRingHom σ.symm,eval₂_comp,eval_map]
  rw [show (σ.symm : ℂ →+* ℂ) ∘ σ ∘ lawCoordinates b.val = lawCoordinates b.val
    from funext fun i ↦ σ.symm_apply_apply _]

theorem continuous_twistLaw (H : HF) : Continuous (twistLaw σ (H := H)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p,rfl⟩
  rw [twistLaw_basic]
  exact LawSpace.basic_open _

theorem continuous_twistOrder (H : HF) : Continuous (twistOrder σ H) := by
  rw [(quotient_laws H).continuous_iff,
    show twistOrder σ H ∘ LawSpace.classOf = LawSpace.classOf ∘ twistLaw σ from
      funext fun b ↦ twistClass_law σ b.locus]
  exact (quotient_laws H).continuous.comp (continuous_twistLaw σ H)

def twistHomeomorph (H : HF) : Classes H ≃ₜ Classes H where
  toEquiv := (twistOrder σ H).toEquiv
  continuous_toFun := continuous_twistOrder σ H
  continuous_invFun := continuous_twistOrder σ.symm H

end FiniteHilbert.Parameters
