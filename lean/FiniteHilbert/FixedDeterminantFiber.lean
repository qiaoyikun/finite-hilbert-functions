import FiniteHilbert.LocalBlockReadout

/-! Package representatives and actual algebra classes in a fixed determinant line. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}

structure Fiber (D : Projection n 2) where
  pencil : Projection n 2
  regular : Regular (tensor pencil) first
  algebraClass : Classes [1,n,2]
  realized : law pencil ∈ orbit algebraClass
  line : system pencil n = system D n

theorem Fiber.orders (U : Fiber D) (t : ℂ) : orderAt U.pencil t n = orderAt D t n := by
  rw [orderAt,orderAt,U.line]

theorem Fiber.roots (U : Fiber D) (t : ℂ) :
    determinant U.pencil (point t (-1)) = 0 ↔ determinant D (point t (-1)) = 0 := by
  apply not_iff_not.mp
  change determinant U.pencil (point t (-1)) ≠ 0 ↔ determinant D (point t (-1)) ≠ 0
  rw [← regular_at,regular_member,U.line,← regular_member,regular_at]

theorem build (g : Regular (tensor D) first) (hp : Records (op g) P)
    (ha : Admissible P) (hl : Shape (size P) (total P t) L) :
    ∃ U : Fiber D, Records (op U.regular) (replace P t L) := by
  have hs : size (replace P t L) = n := by rw [hl.size_eq,hp.dim]; simp [Vec]
  obtain ⟨x,A,h,hx,hr⟩ := (admissible_iff hs).mp (hl.admissible ha)
  exact ⟨⟨A,h,x,hx,same_determinant h g hr hp hl⟩,hr⟩

end FiniteHilbert.Segre.LocalTest
