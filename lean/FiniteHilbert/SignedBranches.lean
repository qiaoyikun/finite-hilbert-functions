import FiniteHilbert.SignedLimits

/-!
# The two exceptional regular parameters
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem branch_move (hc : c^2 = 1) (ht : t ≠ 0) :
    Moves ⟨⟨0,0,c,t,0⟩,1⟩ (regular (some c)).point := by
  let p : Point := ⟨⟨0,0,c,t,0⟩,1⟩
  have he : p.shear (-c/(2*t)) = ⟨⟨c/t^2,-3/(4*t),0,t,0⟩,1⟩ := by
    ext <;> simp [p,Point.shear,Q.shear] <;> field_simp
    · linear_combination 32*c*t^5*hc
    · linear_combination -24*t^3*hc
    · ring
  refine (Moves.shear p (-c/(2*t))).trans ?_
  rw [he]
  have hm := simple_signed (b := -3/(4*t)) (c/t^2) ht one_ne_zero (by field_simp; ring)
  simpa only [one_pow,div_one,div_mul_cancel₀ c (pow_ne_zero 2 ht)] using hm

theorem branch (hc : c^2 = 1) (hw : w.point = ⟨⟨0,0,c,0,0⟩,1⟩) :
    w.algebra ≤ (regular (some c)).algebra := by
  let F (t : ℂ) : Point := ⟨⟨0,0,c,t,0⟩,1⟩
  have hf : Curve F := ⟨⟨.const _,.const _,.const _,.param,.const _⟩,.const _⟩
  apply hf.specializes _ (by rw [← show w.point = F 0 from hw]; exact w.has)
  intro t ht
  exact (regular (some c)).has.moves (branch_move hc ht).symm

theorem plus_below : plus.algebra ≤ (regular (some 1)).algebra :=
  branch (by norm_num) rfl

theorem minus_below : minus.algebra ≤ (regular (some (-1))).algebra :=
  branch (by norm_num) rfl

end FiniteHilbert.BinaryPencil
