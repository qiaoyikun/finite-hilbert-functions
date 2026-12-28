import FiniteHilbert.OrderCounts

/-! Equality, the two order comparisons and the two cover tests, always source first. -/
namespace FiniteHilbert

structure OrderAnswer where
  sameClass : Bool
  forward : Bool
  backward : Bool
  arrow : Bool
  reverseArrow : Bool
  deriving Repr

def OrderAnswer.ofTests {ι : Type*} (order : ι → ι → Bool → Bool)
    (edge : ι → ι → Bool) (s t : ι) (same : Bool) : OrderAnswer :=
  ⟨same,order s t same,order t s same,edge s t,edge t s⟩

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def OrderAnswer.Correct (z : OrderAnswer) (A B : P) : Prop :=
  (z.sameClass = true ↔ A = B) ∧ (z.forward = true ↔ B ≤ A) ∧
    (z.backward = true ↔ A ≤ B) ∧ (z.arrow = true ↔ Arrow A B) ∧
    (z.reverseArrow = true ↔ Arrow B A)

theorem OrderAnswer.Correct.transport {z : OrderAnswer} {A B : P}
    (h : z.Correct A B) (e : P ≃o Q) : z.Correct (e A) (e B) := by
  simpa only [Correct,e.injective.eq_iff,e.le_iff_le,Arrow,apply_covBy_apply_iff] using h

end FiniteHilbert
