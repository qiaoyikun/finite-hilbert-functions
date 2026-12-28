import FiniteHilbert.MinorLaplace
import FiniteHilbert.FiveMinorPairs
import FiniteHilbert.MinorMonomials
import FiniteHilbert.MinorDetLine

/-! Determinants in the common coordinates for the fourth systems. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

theorem left_top : Minors.determinant (pair false) = mon 5 2 := by
  change block false id id = _
  apply form_ext
  intro x y
  rw [block_eval,mon_point]
  simp [five_det,four_det,Matrix.det_fin_three,matrix]
  ring

theorem right_top : Minors.determinant (pair true) = -mon 5 3 := by
  change block true id id = _
  apply form_ext
  intro x y
  rw [block_eval,Pi.neg_apply,mon_point]
  simp [five_det,four_det,Matrix.det_fin_three,matrix]
  ring

theorem left_line : system (pair false) 5 = Submodule.span ℂ {mon 5 2} := by
  rw [det_span,left_top]

theorem right_line : system (pair true) 5 = Submodule.span ℂ {mon 5 3} := by
  rw [det_span,right_top]
  apply le_antisymm <;> rw [Submodule.span_le,Set.singleton_subset_iff]
  · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  simpa using (Submodule.span ℂ {-mon 5 3}).neg_mem (Submodule.mem_span_singleton_self _)

end FiniteHilbert.Segre.Five.MinorExample
