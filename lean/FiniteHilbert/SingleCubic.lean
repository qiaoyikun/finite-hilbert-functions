import FiniteHilbert.CubicMatrixBound
import FiniteHilbert.EquationCost
import FiniteHilbert.TerminalHyperplane

/-!
# A single cubic equation and the complementary hyperplane

Every class outside the largest orbits has fewer parameters than
the generic class when there are at least four variables.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem equation_strict (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (hr : r = 1) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  subst r
  obtain ⟨T,t,ht,hc⟩ := Flow.line_class_cost h k hx
  have hu := hc.trans (Cubic.cost hd hn h.degree ⊥ ht t)
  have hs := h.slots
  rw [hd] at hs
  rw [one_mul]
  omega

theorem single_cubic_strict (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (hm : min r (lastSize H) = 1) (k : Subfield ℂ) {x : Classes H}
    (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have he := h.below_peak hx
  by_cases hr : r = 1
  · exact h.equation_strict hd hn hr k he
  let K := profile (embDim H) (lastDegree H) r
  have hk : lastSize K = r := last_size _ _ _
  have P : Paired H K :=
    (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
      (paired h.letters_pos h.degree h.positive_last (by omega) h.slots)
  have hs : fiberDimension (P.dual x) < embDim K ^ 2 - 1 := by
    rw [P.fiber_eq,← P.letters]
    exact he
  have hu := P.right.equation_strict (P.degree.symm.trans hd)
    (hn.trans_eq P.letters) (by omega) k hs
  rw [P.count_eq,← P.letters,hk,mul_comm] at hu
  exact hu

end FiniteHilbert.Terminal.Shape
