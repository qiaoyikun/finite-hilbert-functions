import FiniteHilbert.MomentProjection
import FiniteHilbert.MomentIncidence
import FiniteHilbert.DistinctEquation

/-! Count distinct values of a projection using a single gcd. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

def System.row (S : System d K) (f : Cached (Array K)) (t : ℕ) : System d K :=
  system d (get (S.image (project d f t)))

theorem Represents.row (h : Represents φ S u) (t : ℕ) :
    Represents φ (S.row S.vectors t) (sample (-u) t) :=
  represents fun _ hj ↦ h.data t hj

def System.score (S : System d K) : ℕ :=
  let a := S.ascending
  d - last d (get (gcdVector d a (diff d a)))

def System.equation (S : System d K) := Dense.distinctEquation d S.ascending

theorem Represents.equation (h : Represents φ S u) :
    S.score = BinaryForms.distinct u ∧
      Reads φ S.score (get S.equation.2) (distinctProduct (BinaryForms.support u)) := by
  have hq := h.ascending.distinctEquation (LongScalar.split_monic u) (LongScalar.split_degree u)
  dsimp only at hq
  rw [LongScalar.support_roots] at hq
  exact hq

theorem Represents.score (h : Represents φ S u) : S.score = BinaryForms.distinct u := h.equation.1

end FiniteHilbert.Moments
