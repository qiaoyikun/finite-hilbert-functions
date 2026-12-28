import FiniteHilbert.MixedMinorTest

/-! At a simple determinant every extra test is vacuous. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

theorem simple_test (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hs : ∀ t, determinant A (point t (-1)) = 0 → orderAt A t n ≤ 1) :
    system A n = system B n ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) := by
  constructor
  · intro he
    apply (mixed_congruence h g (fun _ ↦ false)).mp
    intro t ht
    refine ⟨by rw [orderAt,orderAt,he],?_⟩
    simp only [Bool.false_eq_true,if_false]
    intro b hb hj
    have := hs t ht
    omega
  rintro ⟨f,hf⟩
  exact systems_of_fixed hf n

end FiniteHilbert.SymSq.Minors
