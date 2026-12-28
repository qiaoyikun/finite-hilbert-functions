import FiniteHilbert.ConjugateIdeal
import FiniteHilbert.ConjugateOrder

/-!
# Coefficient conjugation intertwines presentations and radical laws
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

theorem conjugate_presents {p : Space H} {β : Law (radicalDim H)}
    (h : Presents H β p.J) :
    Presents H (conjugate σ β) (twistPoint σ p).J := by
  obtain ⟨hx,_,f,hi,hr,hm⟩ := h
  let e := quotientTwist σ p.J
  let g : Vec (radicalDim H) →ₗ[ℂ] (Trunc H ⧸ transport σ p.J) :=
    e.toLinearMap.comp (f.comp (twist σ (Fin (radicalDim H))).symm.toLinearMap)
  have hg (x) : g (twist σ _ x) = e (f x) := by
    simp only [g,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine ⟨conjugate_locus σ hx,(twistPoint σ p).mem,g,
    e.injective.comp (hi.comp (twist σ _).symm.injective),?_,?_⟩
  · change LinearMap.range g = quotientPower H (transport σ p.J) 1
    rw [← quotientTwist_power,← hr]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨v,rfl⟩ := (twist σ _).surjective x
      exact ⟨_,⟨v,rfl⟩,(hg v).symm⟩
    rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,hg v⟩
  intro x y
  obtain ⟨u,rfl⟩ := (twist σ _).surjective x
  obtain ⟨v,rfl⟩ := (twist σ _).surjective y
  rw [conjugate_mul]
  change g (twist σ _ (β u v)) = g (twist σ _ u) * g (twist σ _ v)
  rw [hg,hg,hg,hm]
  exact quotientTwist_mul σ p.J _ _

theorem classOf_twist (p : Space H) :
    classOf (twistPoint σ p) = twistOrder σ H (classOf p) := by
  change _ = twistClass σ (ofLaw (law p))
  rw [twistClass_law]
  exact classOf_eq (conjugate_presents σ (law_presents p))

end FiniteHilbert.Presentation
