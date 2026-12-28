import FiniteHilbert.RootMatchTest

/-! The common fourth points of two distinct ordered triples form a finite set. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical

variable {x : ℂ}
variable {A B : Vec 3}

def tripleOf (A : Vec 3) := Triple (A 0) (A 1) (A 2)

theorem triple_of_injective (h : Function.Injective A) : tripleOf A :=
  ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩

def fixedFourth (A B : Vec 3) :=
  {x | Cross (A 0) (A 1) (A 2) x (B 0) (B 1) (B 2) x}

theorem fixed_identical (hA : tripleOf A) (hB : tripleOf B)
    (h : ∀ x, x ∈ fixedFourth A B) : A = B := by
  have hi (i : Fin 3) : Cross (A 0) (A 1) (A 2) (A i) (B 0) (B 1) (B 2) (B i) := by
    fin_cases i <;> simp [Cross,num]
    ring
  funext i
  exact line_unique (change_ne _ _) ((cross_iff hA hB).mp (h _)) ((cross_iff hA hB).mp (hi i))

open Polynomial in
theorem fixed_finite (hA : tripleOf A) (hB : tripleOf B) (hn : A ≠ B) :
    (fixedFourth A B).Finite := by
  let term (a b c : ℂ) := (Polynomial.X - C b)*C (c-a)
  let P := term (A 0) (A 1) (A 2) * term (B 1) (B 0) (B 2) -
    term (A 1) (A 0) (A 2) * term (B 0) (B 1) (B 2)
  have he : fixedFourth A B = {x | P.IsRoot x} := by
    ext x
    simp [fixedFourth,Cross,num,IsRoot.def,P,term,sub_eq_zero]
  rw [he]
  apply finite_setOf_isRoot
  intro h
  apply hn
  apply fixed_identical hA hB
  simp [he,h]

end FiniteHilbert.Segre.Four.Chart
