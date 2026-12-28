import FiniteHilbert.LongScalarTagSources
import FiniteHilbert.LongScalarUnique
import FiniteHilbert.FamilyDimensions
import FiniteHilbert.OrderAnswer

/-! All five decisions for two input polynomials over the rationals. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {n d e : ℕ} {a b : ℕ → ℚ}
variable (hd : 2 ≤ d) (hl : d < e)


structure Vertex where
  coeffs : List ℚ
  data : Profile

def inspect (d : ℕ) (a : ℕ → ℚ) : Vertex :=
  ⟨standard (d-2) a, profile (d-2) a⟩

def Tag.lawDimension (d e : ℕ) (S : Tag) := S.dimension d e + Presentation.offset (hilbert d e)

abbrev Answer := OrderAnswer

def answer (x y : Vertex) : Answer :=
  let eq := decide (x.coeffs = y.coeffs)
  let S := x.data.tag
  let T := y.data.tag
  OrderAnswer.ofTests Tag.specializes Tag.arrow S T eq

noncomputable def ofInput (a : ℕ → ℚ) := atPolynomial hd hl.le (polynomial (d-2) a)

theorem inspect_correct (a : ℕ → ℚ) :
    Describes hd hl (inspect d a).data.tag (ofInput hd hl a) :=
  profile_correct hd hl (reads_polynomial _ _)

theorem inspect_dimension (a : ℕ → ℚ) :
    orbitDimension (ofInput hd hl a) = (inspect d a).data.tag.lawDimension d e := by
  rw [Presentation.orbit_shift,(inspect_correct hd hl a).dimension]
  rfl

theorem answer_correct (a b : ℕ → ℚ) :
    let z := answer (inspect d a) (inspect d b)
    let A := ofInput hd hl a
    let B := ofInput hd hl b
    (z.sameClass = true ↔ A = B) ∧ (z.forward = true ↔ B ≤ A) ∧
      (z.backward = true ↔ A ≤ B) ∧ (z.arrow = true ↔ Arrow A B) ∧
      (z.reverseArrow = true ↔ Arrow B A) := by
  have h := inspect_correct hd hl a
  have g := inspect_correct hd hl b
  have he : decide ((inspect d a).coeffs = (inspect d b).coeffs) = true ↔
      ofInput hd hl a = ofInput hd hl b :=
    by rw [decide_eq_true_eq]; exact standard_rational hd hl
  exact ⟨he,h.specializes g he,g.specializes h (he.trans eq_comm),h.arrow g,g.arrow h⟩

end FiniteHilbert.LongScalar
