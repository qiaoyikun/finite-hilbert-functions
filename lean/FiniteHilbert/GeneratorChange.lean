import FiniteHilbert.PresentationParams

/-!
# Input parameters with a prescribed radical law
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {t : Param H} {p : Space H} {b : Locus H}

theorem Maps.change (h : Maps t p) (he : ofLaw t.b = ofLaw b) :
    ∃ s : Param H, Maps s p ∧ s.b = b := by
  obtain ⟨g,hg⟩ := (ofLaw_eq_iff _ _).mp he
  let L := g.toLinearMap.comp t.L
  have hc : Compatible H b.val L := by
    intro x hx y hy
    change g (t.L (x*y)) = b.val (g (t.L x)) (g (t.L y))
    rw [t.compat x hx y hy,hg]
  have hs : Function.Surjective (wide H L) := by
    rw [wide_surjective_iff]
    intro w
    obtain ⟨x,hx,hv⟩ := (wide_surjective_iff _ _).mp h.surj (g.symm w)
    exact ⟨x,hx,show g (t.L x) = w by rw [hv,g.apply_symm_apply]⟩
  have hk (x) : wide H L x = 0 ↔ x ∈ p.J := by
    rw [← h.kernel,wide_eq_zero_iff,wide_eq_zero_iff]
    exact and_congr_right' (map_eq_zero_iff g g.injective)
  obtain ⟨J,hp,hJ⟩ := compatible_presents b.property hc hs
  have : J = p.J := Ideal.ext fun x ↦ (hJ x).symm.trans (hk x)
  subst J
  exact ⟨⟨b,L,hc⟩,⟨hp,hs,hk⟩,rfl⟩

theorem param_of_law (he : classOf p = ofLaw b) :
    ∃ s : Param H, Maps s p ∧ s.b = b := by
  obtain ⟨t,ht⟩ := has_param p
  exact ht.change (ht.class_eq.symm.trans he)

end FiniteHilbert.Presentation
