import FiniteHilbert.OrderedSlopeMatch

/-! Compare the field of normalized slopes with the field of an ordered representative. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}

theorem Gives.le (h : Gives u t) (hr : Set.range u ⊆ (E : Set ℂ)) :
    slopeField k t ≤ E := by
  obtain ⟨hu,he⟩ := h
  exact slope_le.mpr ⟨u,hu,fun i ↦ hr (Set.mem_range_self i),he⟩

theorem Gives.fixed_match (h : Gives u t) (hσ : Fixes (slopeField k t).toSubfield ∅ σ) :
    σ ∘ u ∈ images u := by
  obtain ⟨x,hx⟩ := fiber_nonempty t
  obtain ⟨π,hπ⟩ := h.matching hx
  have he := images_twist σ π hπ
  rw [hσ.1 x (slope_mem k hx)] at he
  exact images.trans hπ (images.inverse he)

theorem Gives.exact_field (h : Gives u t) (hr : Set.range u ⊆ (E : Set ℂ))
    (hp : ∀ σ, Fixes k ∅ σ → σ ∘ u ∈ images u → σ ∘ u = u)
    (hg : E ≤ adjoin k (Set.range u)) : slopeField k t = E := by
  refine le_antisymm (h.le hr) (hg.trans (adjoin_le_iff.mpr ?_))
  rintro _ ⟨i,rfl⟩
  change u i ∈ (slopeField k t).toSubfield
  apply fixed_iff_mem.mp
  intro σ hσ
  have hb : Fixes k ∅ σ :=
    ⟨fun _ hx ↦ hσ.1 _ (base_mem _ hx),hσ.2⟩
  exact congrFun (hp σ hb (h.fixed_match hσ)) i

end FiniteHilbert.Segre.Four.Chart
