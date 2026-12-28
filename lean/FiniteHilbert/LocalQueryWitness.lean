import FiniteHilbert.SingleOrderQuery
import FiniteHilbert.SinglePowerQuery
import FiniteHilbert.FirstLocalQuery

/-! Every eligible coordinate of either short list can separate two admissible partitions. -/
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.LocalTest

variable {n m b j : ℕ} {L M : List ℕ} {mode : Bool}

theorem contrast (hn : 3 ≤ n) (hd : m ≤ n) (hb : 1 ≤ b) (hs : 2*b ≤ m) (mode : Bool) :
    ∃ L M, Contrast n m b mode L M := by
  cases mode with
  | false =>
    by_cases h : b = 1
    · subst b
      exact ⟨_,_,first_contrast hn (by omega) (Or.inl rfl)⟩
    exact ⟨_,_,single_order hd (by omega) hs⟩
  | true =>
    by_cases h : 4 ≤ m
    · exact ⟨_,_,single_power h hd hb hs⟩
    have h1 : b = 1 := by omega
    subst b
    exact ⟨_,_,first_contrast hn (by omega) (Or.inr (by omega))⟩

end FiniteHilbert.Segre.LocalTest
