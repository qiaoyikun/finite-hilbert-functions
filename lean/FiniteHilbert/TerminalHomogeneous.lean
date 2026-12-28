import FiniteHilbert.TerminalForms

/-!
# The canonical top form of an element in the last power

This identification uses the truncated polynomial coordinates. It
does not require choosing a splitting of the quotient ideal.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic MvPolynomial
namespace FiniteHilbert.Terminal

variable {H : HF}

abbrev Forms (H : HF) := homogeneousSubmodule (Fin (embDim H)) ℂ (lastDegree H)

def homogeneousEquiv (H : HF) : Forms H ≃ₗ[ℂ] W H where
  toFun p := ⟨proj H p.val,by
    change proj H p.val ∈ plusIdeal H ^ lastDegree H
    rw [plusIdeal,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (homogeneous_mem_variable_power p.property)⟩
  map_add' x y := Subtype.ext (map_add (proj H) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (proj H) c x.val)
  invFun z := ⟨part (le_refl (lastDegree H)) z.val,by
    obtain ⟨p,hp,he⟩ := PlaneCubic.top (H := H) rfl z.property
    rw [← he,part_proj]
    exact homogeneousComponent_mem _ _⟩
  left_inv p := Subtype.ext (by
    change part _ (proj H p.val) = p.val
    rw [part_proj,homogeneousComponent_of_mem p.property,if_pos rfl])
  right_inv z := Subtype.ext (last_recover z)

theorem sample_form (p : Forms H) (v : Vec (embDim H)) :
    sample v (homogeneousEquiv H p) = aeval v p.val := by
  change aeval v ((homogeneousEquiv H).symm (homogeneousEquiv H p)).val = _
  rw [LinearEquiv.symm_apply_apply]

end FiniteHilbert.Terminal
