import FiniteHilbert.PencilRankTest
import FiniteHilbert.PencilRegularClasses

/-! The rank classification for two quadratic outputs and two quadratic relations. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.RegularPencil

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]}

theorem ranks_iff (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    x = y ↔ ∃ a b c d, RankChange (op h) (op k) a b c d := by
  rw [class_iff hx hy h k]
  exact projective_iff rfl

theorem all_powers_iff (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    x = y ↔ ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ ∀ (r s : ℂ) (j : ℕ), 1 ≤ j → j ≤ n →
      powerRank (op h) (r*a+s*c) (r*b+s*d) j = powerRank (op k) r s j := by
  rw [class_iff hx hy h k,homogeneous_iff rfl]
  simp only [Vec,finrank_pi, Fintype.card_fin]

theorem dual_ranks_iff {x' y' : Classes [1,n,q]}
    (hp : DualPair x x') (hp' : DualPair y y') (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    x' = y' ↔ ∃ a b c d, RankChange (op h) (op k) a b c d := by
  rw [← ranks_iff hx hy h k]
  constructor
  · rintro rfl
    exact hp.symm.unique hp'.symm
  rintro rfl
  exact hp.unique hp'

end FiniteHilbert.RegularPencil
