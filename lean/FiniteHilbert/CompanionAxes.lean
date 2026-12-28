import HilbertModality.PencilDefs
import FiniteHilbert.DiagonalProducts

/-! Compare the explicit last two axes of the companion with the splitting used for quadratic laws. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

def takeInputs (c : Vec 4) : Vec 6 →ₗ[ℂ] Vec 4 where
  toFun x i := c i * x (Pencil.idx i)
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; simp [mul_left_comm]

def onOutputs (A B : Vec 2) : Vec 6 →ₗ[ℂ] Vec 2 where
  toFun x := x 4 • A + x 5 • B
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add,smul_smul]

def change (c : Vec 4) (A B : Vec 2) : Vec 6 →ₗ[ℂ] Vec 6 :=
  (Quad.left 4 2).comp (takeInputs c) + (Quad.right 4 2).comp (onOutputs A B)

theorem change_front (c : Vec 4) (A B : Vec 2) (z : Vec 6) :
    Quad.front 4 2 (change c A B z) = takeInputs c z := by
  rw [change,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_add,
    Quad.front_left,Quad.front_right,add_zero]

theorem change_a (c : Vec 4) (A B : Vec 2) :
    change c A B Pencil.a = Quad.right 4 2 A := by
  have hi : takeInputs c Pencil.a = 0 := by
    funext i
    fin_cases i <;> simp [takeInputs,Pencil.a,Pencil.idx,basisVector,Pi.single_apply,Fin.ext_iff]
  rw [change,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hi,map_zero,zero_add]
  simp [onOutputs,Pencil.a,basisVector]

theorem change_b (c : Vec 4) (A B : Vec 2) :
    change c A B Pencil.b = Quad.right 4 2 B := by
  have hi : takeInputs c Pencil.b = 0 := by
    funext i
    fin_cases i <;> simp [takeInputs,Pencil.b,Pencil.idx,basisVector,Pi.single_apply,Fin.ext_iff]
  rw [change,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hi,map_zero,zero_add]
  simp [onOutputs,Pencil.b,basisVector]

theorem change_bijective (hc : ∀ i, c i ≠ 0)
    (hi : ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0) :
    Function.Bijective (change c A B) := by
  refine (fun h ↦ ⟨h,LinearMap.injective_iff_surjective.mp h⟩) ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  have he := change_front c A B z
  rw [hz,map_zero] at he
  have h₀ (i) : z (Pencil.idx i) = 0 :=
    (mul_eq_zero.mp (show c i * z (Pencil.idx i) = 0 from congrFun he.symm i)).resolve_left (hc i)
  have ho : onOutputs A B z = 0 := by
    apply Quad.right_injective 4 2
    simpa only [change,LinearMap.add_apply,LinearMap.comp_apply,← he,map_zero,zero_add] using hz
  have hl := hi (z 4) (z 5) ho
  funext i
  fin_cases i
  · exact h₀ 0
  · exact h₀ 1
  · exact h₀ 2
  · exact h₀ 3
  · exact hl.1
  exact hl.2

end FiniteHilbert.Segre.Four.Chart
