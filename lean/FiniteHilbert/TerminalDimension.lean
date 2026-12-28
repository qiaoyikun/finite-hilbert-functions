import FiniteHilbert.TerminalReverse
import FiniteHilbert.TerminalTopology
import HilbertModality.FiberCells
import HilbertModality.Union

/-!
# The presentation dimension of every subset is preserved

No constructibility or orbit-invariance restriction is imposed on S.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF}

theorem chart_range (S : Set (Space H)) (u : Marks H) :
    chart H (Space.J '' S) u =
      Set.range (fun a : {b : Entry u // b.point ∈ S} ↦ chartCoords a.val) := by
  ext z
  constructor
  · rintro ⟨_,⟨J,hJ,rfl⟩,q,hq,hk,he⟩
    exact ⟨⟨⟨J,q,hq,hk⟩,hJ⟩,funext fun i ↦ (he i.1 i.2).symm⟩
  rintro ⟨⟨b,hb⟩,rfl⟩
  exact ⟨b.point.J,⟨b.point,hb,rfl⟩,b.q,b.norm.1,b.norm.2,fun _ _ ↦ rfl⟩

variable (h : Paired H K)

theorem dim_le (S : Set (Space H)) :
    idealDim H (Space.J '' S) ≤ idealDim K (Space.J '' (h.opposite '' S)) := by
  refine iSup_le fun u ↦ ?_
  let A := {b : Entry u // b.point ∈ S}
  rw [chart_range]
  cases isEmpty_or_nonempty A with
  | inl hempty =>
    rw [Set.range_eq_empty,affineDim_empty]
    exact bot_le
  | inr hA =>
    obtain ⟨a⟩ := hA
    obtain ⟨v,⟨c⟩⟩ := h.charts a.val
    let f (b : A) := chartCoords b.val
    let g (b : A) := chartCoords (c.send b.val)
    have hp (i) : PolyOn g (fun b ↦ f b i) := by
      obtain ⟨p,hp⟩ := c.backward a.val i
      exact ⟨p,fun b ↦ hp b.val⟩
    refine (affineDim_param_le (x := f) (y := g) hp).trans
      (le_iSup_of_le v (affineDim_mono ?_))
    rw [chart_range]
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨c.send b.val,⟨b.val.point,b.property,rfl⟩⟩,rfl⟩

theorem dim_eq (S : Set (Space H)) :
    idealDim K (Space.J '' (h.opposite '' S)) = idealDim H (Space.J '' S) := by
  apply le_antisymm _ (h.dim_le S)
  have he := h.flip.dim_le (h.opposite '' S)
  have hs : h.flip.opposite '' (h.opposite '' S) = S := by
    rw [Set.image_image,show (fun a ↦ h.flip.opposite (h.opposite a)) = id from
      funext h.opposite_opposite,Set.image_id]
  rwa [hs] at he

end FiniteHilbert.Terminal.Paired
