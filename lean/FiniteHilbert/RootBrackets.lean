import FiniteHilbert.RootFrames
import FiniteHilbert.RootInvariants

/-!
# Brackets in projective dimension one
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def bracket (x y : Vec 2) := x 0 * y 1 - x 1 * y 0

theorem bracket_smul (x y : Vec 2) (c e : ℂ) :
    bracket (c • x) (e • y) = c * e * bracket x y := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul]
  ring

theorem bracket_tip (a b : ℂ) : bracket (tip a) (tip b) = b - a := by
  simp [bracket]

theorem bracket_line (x : Vec 2) (a : ℂ) :
    bracket x (tip a) = 0 ↔ OnLine x a := by
  rw [bracket,tip_one,tip_zero,mul_one,sub_eq_zero,mul_comm,eq_comm]
  rfl

def delta (g : GL₂) := bracket (g ![1,0]) (g ![0,1])

theorem bracket_map (g : GL₂) (x y : Vec 2) :
    bracket (g x) (g y) = delta g * bracket x y := by
  have lin (z : Vec 2) : g z = z 0 • g ![1,0] + z 1 • g ![0,1] := by
    rw [← g.map_smul,← g.map_smul,← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [lin x,lin y]
  simp only [delta,bracket,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem delta_ne (g : GL₂) : delta g ≠ 0 := by
  have he := bracket_map g.symm (g ![1,0]) (g ![0,1])
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at he
  change (1:ℂ)*1 - 0*0 = delta g.symm * delta g at he
  intro hn
  simp [hn] at he

theorem head_product {g : GL₂} (hg : Matches g.toLinearMap u v) (i j : Fin d) :
    g (tip (u i)) 0 * g (tip (u j)) 0 * (v j - v i) =
      delta g * (u j - u i) := by
  rw [← bracket_tip,← bracket_smul,← bracket_tip,← bracket_map]
  exact congrArg₂ bracket (line_rep (hg i)).symm (line_rep (hg j)).symm

end FiniteHilbert.BinaryForms
