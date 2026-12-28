import FiniteHilbert.TerminalBinaryModality
import HilbertModality.CubicHyperplane
import HilbertModality.PencilFourUpper

/-!
# Three complementary pairs in the modality-one list

Use two estimates from the companion library and the general
binary orbit argument, each on just one side of the duality.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

theorem complementary {n d q r : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hr : 0 < r) (hs : q + r = monomialCount n d) :
    (∃ e : Classes (profile n d q) ≃o Classes (profile n d r),
      ∀ S, familyDimension (e '' S) = familyDimension S) ∧
    (∀ m, ModalityAtLeast (profile n d q) m ↔ ModalityAtLeast (profile n d r) m) := by
  have h := paired hn hd hq hr hs
  exact ⟨⟨h.orderIso,h.family_eq⟩,h.modality_iff⟩

theorem Paired.one_of_upper {H K : HF} (h : Paired H K)
    (hp : embDim H ^ 2 ≤ lastSize K * lastSize H) (hu : ModalityAtMost H 1) :
    ModalityExactly K 1 :=
  (h.exactly_iff 1).mp ⟨h.left.lower_modality (by omega),hu⟩

theorem pencils : ModalityExactly [1,4,8] 1 :=
  (paired (n := 4) (d := 2) (q := 2) (r := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)).one_of_upper
      (by decide) Pencil4.upper

theorem cubics : ModalityExactly [1,3,6,9] 1 :=
  (paired (n := 3) (d := 3) (q := 1) (r := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide)).one_of_upper
      (by decide) PlaneCubic.one

theorem quartics : ModalityExactly [1,2,3,4,4] 1 :=
  (paired (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)).one_of_upper
      (by decide) (((shape (n := 2) (d := 4) (q := 1) (r := 4)
        (by decide) (by decide) (by decide) (by decide)).binary_modality rfl).2)

end FiniteHilbert.Terminal
