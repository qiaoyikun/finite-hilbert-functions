import FiniteHilbert.FixedRelations
import FiniteHilbert.TerminalConjugation
import FiniteHilbert.TerminalLine

/-!
# A rational ideal line always has a rational generator

Field-of-definition criterion for the single relation in any number
of variables. Here rational means fixed over the given subfield.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} (h : Shape H 1) {a : Classes H} {k : Subfield ℂ}

theorem fixed_generator (ha : Descent.HasForm k a) :
    ∃ (z : W H) (hz : z ≠ 0), h.point hz = a ∧
      ∀ σ, Fixes k ∅ σ → topTwist σ H z = z := by
  obtain ⟨p,he,B,hB⟩ := form_iff_fixed_relations.mp ha
  obtain ⟨hl,hd⟩ := h.subspace p.mem
  let i : Fin (finrank ℂ (plain p.J)) := ⟨0,by omega⟩
  let z : W H := ⟨(B i).val,hl (B i).property⟩
  have hz : z ≠ 0 := fun h ↦ B.ne_zero i (Subtype.ext (congrArg (fun v : W H ↦ v.val) h))
  refine ⟨z,hz,?_,fun σ hσ ↦ Subtype.ext (hB σ hσ i)⟩
  rw [point,h.line_of_mem hz (show z ∈ plane p from (B i).property),he]

theorem form_of_generator {z : W H} (hz : z ≠ 0)
    (hf : ∀ σ, Fixes k ∅ σ → topTwist σ H z = z) : Descent.HasForm k (h.point hz) := by
  apply form_of_stable (p := h.line hz) rfl
  intro σ hσ
  refine (h.line_of_mem hz ?_).symm
  have hu := (twist_plane σ (h.line hz) z).mpr (by
    rw [plane_line]
    exact Submodule.mem_span_singleton_self z)
  rwa [hf σ hσ] at hu

theorem form_iff_generator (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm k a ↔ ∃ (z : W H) (hz : z ≠ 0), h.point hz = a ∧
      ∀ σ, Fixes k ∅ σ → topTwist σ H z = z := by
  refine ⟨h.fixed_generator,?_⟩
  rintro ⟨z,hz,rfl,hf⟩
  exact h.form_of_generator hz hf

end FiniteHilbert.Terminal.Shape
