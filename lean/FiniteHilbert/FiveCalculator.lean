import FiniteHilbert.FiveRecognize
import FiniteHilbert.LongScalarAnswer

/-! The displayed canonical coefficients suffice for the projective parameter test. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {e : ℕ} (he : 5 < e) {a : ℕ → K} {p : ℂ[X]}


def onVertex (v : Vertex) : Option (Option ℚ) := recognize (entries v.coeffs)

theorem onVertex_correct (a : ℕ → ℚ) (t : Option ℂ) :
    (onVertex (inspect 5 a)).map (Option.map (Rat.castHom ℂ)) = some t ↔
      ofInput (d := 5) (by decide) he a = R he t := by
  rw [onVertex,inspect,standard_entries,recognize_correct he (reads_polynomial 3 _)]
  exact (congrArg (· = R he t) (canonical_rational (d := 5) (by decide) he a)).to_iff

end FiniteHilbert.LongScalar.Five
