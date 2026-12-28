import FiniteHilbert.QuarticTests
import FiniteHilbert.SmallDiagram

/-! The F6 diagram, with both incomparable intermediate classes. -/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.ScalarTail.Four

variable {s : ℕ} (B : BasisAt s)

theorem necessary (i j : Fin 5) (h : Degenerates (table B i) (table B j)) :
    j = i ∨ j ∈ Fixed.f6.below i := by
  unfold table at h
  have hl := test_last (by omega) h
  have hd := test_det (by omega) h
  have hf := test_first (by omega) h
  fin_cases i <;> fin_cases j <;>
    first | decide | norm_num [rep,quartic,cubic] at hl hd hf

theorem step (i j : Fin 5) (h : j ∈ Fixed.f6.children i) :
    Degenerates (table B i) (table B j) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := edges B
  have hc : ∀ p q, q ∈ Fixed.f6.children p →
      p = 0 ∧ q = 1 ∨ p = 0 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨ p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 4 :=
    by decide
  rcases hc i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

def diagram (s : ℕ) : Fixed.f6.Vertex ≃o Classes (Quartic.F s) :=
  let B := (family4 s).frame.some
  Fixed.f6.diagram (table B) (fun _ ↦ (family4 s).mem B _) (cover B) (step B) (necessary B)

end FiniteHilbert.ScalarTail.Four
