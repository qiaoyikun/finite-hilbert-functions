import FiniteHilbert.SegreMove
import FiniteHilbert.SegreScore

/-! Invariance under projective equivalence even when block lengths repeat. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {L M : Blocks K} {a b c d x y : K}

theorem move_inj (hd : a*d-b*c ≠ 0) (hx : a+b*x ≠ 0) (hy : a+b*y ≠ 0) :
    move a b c d x = move a b c d y ↔ x = y := by
  rw [move,move,div_eq_div_iff hx hy]
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(x-y) = 0 by linear_combination he)).resolve_left hd
  rintro rfl
  rfl

theorem total_move (hd : a*d-b*c ≠ 0) (h : Avoids L a b) (hx : a+b*x ≠ 0) :
    total (moved L a b c d) (move a b c d x) = total L x := by
  unfold total moved
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
  simp only [Function.comp_apply,move_inj hd (h y hy) hx]

theorem score_move (hd : a*d-b*c ≠ 0) (h : Avoids L a b) :
    score (moved L a b c d) = score L := by
  apply Prod.ext
  · simp [score,blockSquare,moved,Function.comp_def]
  change rootSquare _ = rootSquare _
  unfold rootSquare
  unfold moved
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
  exact congrArg (y.2 * ·) (total_move hd h (h y hy))

theorem Match.score_eq (h : Match L M) : score L = score M := by
  obtain ⟨a,b,c,d,hd,ha,hp⟩ := h
  exact (score_move hd ha).symm.trans (score_perm hp)

end FiniteHilbert.Segre
