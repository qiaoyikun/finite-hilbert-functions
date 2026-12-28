import FiniteHilbert.RegularReadout
import FiniteHilbert.TopQuarticClass

/-! For regular pencils the determinant line and the two lower widths are complete. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Projection 4 2} {x y : Classes [1,4,2]}

theorem generic_of_unlabeled {v : TerminalQuartic.Vertex} (h : HasDet x v)
    (hu : ¬∃ l : TerminalQuartic.Label, l.vertex = v) :
    ∃ t : Parameter, v = .regular t.val ∧ x = generic t := by
  rcases core_full x with ⟨i,rfl⟩|⟨t,rfl⟩
  · rcases cases_core i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [fixed_reg] at h
      exact (hu ⟨determinantName (kind j),
        (determinantName_vertex _).trans ((hasDet_discrete j).unique h)⟩).elim
    rw [fixed_sing] at h
    exact (h.regular (point_in_locus j)).elim
  exact ⟨t,h.unique (hasDet_generic t),rfl⟩

theorem regular_unique (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (hx : x ∉ SingularPencil.locus 4)
    (h₂ : width A 2 = width B 2) (h₃ : width A 3 = width B 3) (h₄ : Matches A B 4) :
    x = y := by
  obtain ⟨v,hv,hw⟩ := common_quartic ha hb h₄ hx
  by_cases h : ∃ l : TerminalQuartic.Label, l.vertex = v
  · obtain ⟨l,rfl⟩ := h
    rw [← regular_correct ha hv,← regular_correct hb hw,h₂,h₃]
  obtain ⟨s,rfl,rfl⟩ := generic_of_unlabeled hv h
  obtain ⟨t,he,rfl⟩ := generic_of_unlabeled hw h
  exact congrArg generic (Subtype.ext (TerminalQuartic.Vertex.regular.inj he))

end FiniteHilbert.Segre.Four.Probe
