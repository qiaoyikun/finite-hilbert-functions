import FiniteHilbert.DistinctSubset
import FiniteHilbert.MonicQuotient
import FiniteHilbert.DenseLayers

/-! Split a monic squarefree polynomial by one coefficient test on its roots. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]} {E : Finset ℂ}

variable [DecidableEq K]

def cut (d : ℕ) (a b : ℕ → K) : Array K × Array K :=
  let c := get (gcdVector d a b)
  (monic d c,quotient d a c)

theorem Reads.cut (ha : Reads φ d a (distinctProduct E)) (hb : Reads φ d b q) :
    let F := Dense.cut d a b
    Reads φ d (get F.1) (distinctProduct (keep E q)) ∧
      Reads φ d (get F.2) (distinctProduct (remove E q)) := by
  dsimp only [Dense.cut]
  obtain ⟨g,hg,h⟩ := gcdVector_correct ha hb
  have hn := h.nonzero (distinctProduct_monic _).ne_zero
  exact ⟨hg.monic hn h.gcd_keep,ha.quotient hg hn (distinctProduct_monic _) h.complement⟩

end FiniteHilbert.Dense
