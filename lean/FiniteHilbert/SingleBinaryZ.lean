import FiniteHilbert.SingleBinary
import FiniteHilbert.ScalarTableZ

/-!
# Integral multiplication in arbitrary binary degree

The replacement is given as a sparse sum in the same monomial basis.
-/

open HilbertModality FiniteHilbert.ScalarTail FiniteHilbert.IntegralTable
namespace FiniteHilbert.SingleBinary

variable {d m : ℕ} (z : Entry (Index d))

def wordZ (p q : ℕ) : Entry (Index d) :=
  if hq : 0 < q then
    if h : p+q < d+1 then atom (.inr (mixed p q hq h)) else []
  else if p = d then z else pureZ p

def tableZ (d : ℕ) (z : Entry (Index d)) : IntegralTable :=
  number fun i j : Index d ↦ wordZ z (xp i + xp j) (yp i + yp j)

theorem eval_wordZ (B : Base d m) (p q : ℕ) :
    eval B (wordZ z p q) = word B (eval B z) p q := by
  unfold wordZ word
  split_ifs <;> simp [eval_pureZ]

theorem tableZ_correct {H : HF} (B : Base d (radicalDim H))
    (r : Vec (radicalDim H)) (hr : eval B z = r) (h : product B r ∈ X H) :
    (tableZ d z).Represents (ofLaw (H := H) ⟨product B r,h⟩) := by
  apply number_represents _ _ B
  intro i j
  change product B r (B i) (B j) = _
  rw [product_basis,eval_wordZ,hr]

end FiniteHilbert.SingleBinary
