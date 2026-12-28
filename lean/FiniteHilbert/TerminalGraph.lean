import FiniteHilbert.TerminalProjections

/-!
# Graphs of maps from one terminal plane to its complement
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

abbrev Complement := ↥(LinearMap.ker (h.restrict a))
abbrev Parameter := ↥(plane a.point) →ₗ[ℂ] h.Complement a

include h in
theorem exists_space : Nonempty (Space H) := by
  have := finiteDimensional_trunc H
  have hl : r ≤ finrank ℂ (W H) := by rw [h.size]; omega
  let e := Fin.castLEEmb hl
  have hi := (finBasis ℂ (W H)).linearIndependent.comp e e.injective
  exact ⟨h.present _ ((finrank_span_eq_card hi).trans (Fintype.card_fin r))⟩

theorem restrict_range : LinearMap.range (h.restrict a) = plane a.point := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact h.restrict_mem a x
  exact fun x hx ↦ ⟨x,h.restrict_fix a hx⟩

theorem complement_dim : finrank ℂ (h.Complement a) = lastSize H := by
  have := finiteDimensional_trunc H
  have he := (h.restrict a).finrank_range_add_finrank_ker
  rw [h.restrict_range,h.plane_dim,h.size,add_comm (lastSize H)] at he
  exact Nat.add_left_cancel he

theorem parameter_dim : finrank ℂ (h.Parameter a) = r * lastSize H := by
  have := finiteDimensional_trunc H
  exact (finrank_linearMap ℂ ℂ (plane a.point) (h.Complement a)).trans
    (by rw [h.plane_dim,h.complement_dim])

/-- The component in the relation space of the base point. -/
def relationPart : Trunc H →ₗ[ℂ] plane a.point :=
  LinearMap.codRestrict _ (LinearMap.codRestrict (W H) (residual a)
    (fun x ↦ (h.subspace a.point.mem).1 (residual_mem a x))) (fun x ↦ residual_mem a x)

theorem relationPart_val (x : Trunc H) : (h.relationPart a x).val.val = residual a x := rfl

theorem relationPart_fix (x : plane a.point) : h.relationPart a x.val.val = x :=
  Subtype.ext (Subtype.ext (residual_fix a x.property))

theorem relationPart_zero (y : h.Complement a) : h.relationPart a y.val.val = 0 :=
  Subtype.ext (show h.restrict a y.val = 0 from y.property)

def graph (f : h.Parameter a) : plane a.point →ₗ[ℂ] W H :=
  (plane a.point).subtype + (LinearMap.ker (h.restrict a)).subtype.comp f

theorem graph_val (f : h.Parameter a) (x) :
    h.graph a f x = x.val + (f x).val := rfl

theorem graph_part (f : h.Parameter a) (x) :
    h.relationPart a (h.graph a f x).val = x := by
  rw [graph_val,Submodule.coe_add,map_add,relationPart_fix,relationPart_zero]
  exact Subtype.ext (Subtype.ext (add_zero x.val.val))

theorem graph_dim (f : h.Parameter a) :
    finrank ℂ (LinearMap.range (h.graph a f)) = r := by
  have hi : Function.LeftInverse (fun w : W H ↦ h.relationPart a w.val) (h.graph a f) :=
    h.graph_part a f
  rw [LinearMap.finrank_range_of_inj hi.injective,h.plane_dim]

def graphPoint (f : h.Parameter a) := h.present _ (h.graph_dim a f)

end FiniteHilbert.Terminal.Shape
