import FiniteHilbert.MomentMarks
import FiniteHilbert.MarkedVector

/-! The symbolic vector specializes at each root to the correct normalized mark. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

variable [DecidableEq K]
variable {M : Array K} {a c : ℕ → Array K}

open BinaryForms

def System.vectors (S : System d K) : Cached (Array K) :=
  S.canonical S.mark

theorem Represents.vectors (h : Represents φ S u) (i : Fin d) (j : Fin (d+1)) :
    val d φ (u i) (S.vectors j) = Marked.vector (-u) i j := by
  rw [System.vectors,h.canonical,h.mark]
  rfl

end FiniteHilbert.Moments
