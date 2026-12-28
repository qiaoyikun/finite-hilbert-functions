import FiniteHilbert.FixedLimitClasses
import FiniteHilbert.FixedClosureCriterion
import FiniteHilbert.StrictSpecialization

/-! Detect when an ordered limit remains strict in the algebra order. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

variable {m : ℕ} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]}

theorem Limit.reverse_iff (e : Limit A B) (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (ha : law A ∈ FiniteHilbert.orbit a)
    (hb : law B ∈ FiniteHilbert.orbit b) : Limit B A ↔ a = b := by
  refine ⟨fun r ↦ le_antisymm (r.le hb ha) (e.le ha hb),fun he ↦ ?_⟩
  obtain ⟨L,hl⟩ := Segre.record (op h)
  obtain ⟨M,hm⟩ := Segre.record (op g)
  have hx : Has A L := ⟨h,hl⟩
  have hy : Has B M := ⟨g,hm⟩
  have hh := (limit_iff_dominance hx hy).mp e
  have hp := (dominant_eq_iff ⟨A,h,ha,hl⟩ ⟨B,g,hb,hm⟩ hh).mp he
  exact subset_lawClosure _ (hy.orbit (hx.perm hp))

theorem Limit.strict_iff (e : Limit A B) (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (ha : law A ∈ FiniteHilbert.orbit a)
    (hb : law B ∈ FiniteHilbert.orbit b) :
    b < a ↔ ∃ k ≤ n, n ≤ 2*k ∧ system B k < system A k := by
  rw [lt_iff_le_and_ne,and_iff_right (e.le ha hb),ne_comm,Ne,
    ← e.reverse_iff h g ha hb,upper_iff g h]
  push_neg
  exact exists_congr fun k ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ (lt_iff_le_not_ge.trans (and_iff_right (e.inclusion k))).symm

theorem Limit.polar_strict_iff (e : Limit A B) (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ FiniteHilbert.orbit a) (hb : law B ∈ FiniteHilbert.orbit b) :
    y < x ↔ ∃ k ≤ n, n ≤ 2*k ∧ system B k < system A k := by
  rw [← e.strict_iff h g ha hb,lt_iff_le_not_ge,lt_iff_le_not_ge,
    polar_le_iff hx hy,polar_le_iff hy hx]

end FiniteHilbert.SymSq.Fixed
