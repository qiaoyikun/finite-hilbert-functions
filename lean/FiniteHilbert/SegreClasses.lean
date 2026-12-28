import FiniteHilbert.SegreMatch
import FiniteHilbert.PencilRegularClasses

/-! The elementary divisors classify regular algebra pencils on both sides of duality. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

theorem class_iff (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first)
    (hL : Records (op h) L) (hM : Records (op k) M) :
    x = y ↔ Match L M :=
  (RegularPencil.class_iff hx hy h k).trans (hL.projective_iff hM)

theorem dual_iff {x' y' : Classes [1,n,q]} (hp : DualPair x x') (hk : DualPair y y')
    (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first)
    (hL : Records (op h) L) (hM : Records (op k) M) :
    x' = y' ↔ Match L M := by
  rw [← class_iff hx hy h k hL hM]
  constructor
  · rintro rfl
    exact hp.symm.unique hk.symm
  rintro rfl
  exact hp.unique hk

end FiniteHilbert.Segre
