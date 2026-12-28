import FiniteHilbert.ChosenProjection

/-!
# Quotient coordinates on any chosen representative of a class
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF}

theorem projection_of_point {b : Space H} {a : Classes H} (ha : classOf b = a) :
    ∃ π : Trunc H →ₐ[ℂ] a.out.val.carrier, Function.Surjective π ∧
      Ideal.map π (plusIdeal H) = maximal a.out.val ∧ ∀ t, π t = 0 ↔ t ∈ b.J := by
  obtain ⟨f,hf,_,hm⟩ := a.out.property.exists_trunc_projection
  obtain ⟨c,hc,he⟩ := point_of_projection (a := a) hf hm
  obtain ⟨σ,hσ⟩ := (mem_fiber_iff c b).mp (he.trans ha.symm)
  refine ⟨f.comp σ.toAlgHom,hf.comp σ.surjective,?_,fun t ↦ ?_⟩
  · rw [← map_plusIdeal σ] at hm
    change Ideal.map f.toRingHom (Ideal.map σ.toRingEquiv.toRingHom (plusIdeal H)) = _ at hm
    rw [Ideal.map_map] at hm
    exact hm
  change f (σ t) = 0 ↔ _
  rw [← RingHom.mem_ker,← hc,hσ,
    Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective]
  exact ⟨fun ⟨w,hw,he'⟩ ↦ (σ.injective he') ▸ hw,fun ht ↦ ⟨_,ht,rfl⟩⟩


theorem binary_generators {L : HF} {a : Classes (1::2::L)}
    {π : Trunc (1::2::L) →ₐ[ℂ] a.out.val.carrier}
    (hm : Ideal.map π (plusIdeal (1::2::L)) = maximal a.out.val) :
    Binary.Gen a.out.val (π (truncVar (1::2::L) (0 : Fin 2)))
      (π (truncVar (1::2::L) (1 : Fin 2))) := by
  let p : Fin 2 → a.out.val.carrier := fun i ↦ π (truncVar (1::2::L) i)
  have he : maximal a.out.val = Ideal.span ({p 0,p 1} : Set a.out.val.carrier) := by
    rw [← hm,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
    apply congrArg Ideal.span
    change Set.range p = _
    ext z
    simp [Fin.exists_fin_two,eq_comm]
  change Binary.Gen _ (p 0) (p 1)
  exact ⟨by rw [he]; exact Ideal.subset_span (by simp),
    by rw [he]; exact Ideal.subset_span (by simp),
    fun z hz ↦ Ideal.mem_span_pair.mp (he ▸ hz)⟩

end FiniteHilbert.Presentation
