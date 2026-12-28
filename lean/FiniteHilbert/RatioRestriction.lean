import FiniteHilbert.LocalRestriction
import FiniteHilbert.MinorRatio
import FiniteHilbert.OperatorFullSpan

/-! The restriction of the entire minor space equals the evaluated operator span. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2} {F G : Forms 2}

theorem ratio_line (h : Regular (tensor A) first) (v w : Fin k → Vec n) :
    evalLine (operatorMinor (op h) v (h.pairing ∘ w)) = restrictLine (minor A v w) := by
  funext z
  have he : shift (op h) 0 = op h := by ext x; simp [shift_apply]
  simpa only [he,zero_add] using ratio_minor h v w 0 z

theorem ratio_image (h : Regular (tensor A) first) (k : ℕ) :
    (system A k).map restrictLine = (allSpace (op h) k).map evalLine := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact ⟨_,all_mem _ _ _,ratio_line h v w⟩
  rw [Submodule.map_le_iff_le_comap,all_le]
  intro v l
  let w := h.pairing.symm ∘ l
  have hw : h.pairing ∘ w = l := funext fun i ↦ h.pairing.apply_symm_apply (l i)
  rw [← hw]
  exact ⟨_,mem A v w,(ratio_line h v w).symm⟩

end FiniteHilbert.SymSq.Minors
