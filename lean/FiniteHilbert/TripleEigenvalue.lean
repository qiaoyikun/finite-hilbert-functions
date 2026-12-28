import FiniteHilbert.RepeatedPencils
import FiniteHilbert.AdjoinStabilizer
import FiniteHilbert.QuadraticDerivations

/-! Three rotations and two rescalings at the pencil with a triple semisimple root. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.OrbitParam
namespace FiniteHilbert.Segre.Four

open Matrix

theorem repeated_nine : law (diagPair 0) ∈ orbit (discrete 9) := by
  apply Fits.row (i := 9)
  exact (repeated_fits 0).perm (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))

def rotations (w : Vec 5) : Endom 4 :=
  Matrix.toLin' !![w 0,w 1,0,w 2; -w 1,w 0,0,w 3; 0,0,w 4,0; -w 2,-w 3,0,w 0]

def rescale (w : Vec 5) : Endom 2 :=
  Matrix.toLin' !![2*w 0,2*(w 4-w 0); 0,2*w 4]

theorem rotations_mem (w : Vec 5) :
    rotations w ∈ stabilizer (LinearMap.ker (diagPair 0)) := by
  rw [stabilizer_iff_tensor (surj_of_orbit repeated_nine)]
  refine ⟨rescale w,?_⟩
  intro x y
  funext i
  fin_cases i <;>
    simp [diagPair,tensor_pencil,Gram.form,rotations,rescale,mulVec,dotProduct,
      Fin.sum_univ_four,Fin.sum_univ_two] <;> ring

def fiveDirections : Vec 5 →ₗ[ℂ] stabilizer (LinearMap.ker (diagPair 0)) where
  toFun w := ⟨rotations w,rotations_mem w⟩
  map_add' w v := by
    apply Subtype.ext
    change rotations _ = rotations _ + rotations _
    unfold rotations
    rw [← map_add]
    apply congrArg
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c w := by
    apply Subtype.ext
    change rotations _ = c • rotations _
    unfold rotations
    rw [← map_smul]
    apply congrArg
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp

theorem five_injective : Function.Injective fiveDirections := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have he : rotations w = 0 := congrArg Subtype.val hw
  have hm := Matrix.toLin'.map_eq_zero_iff.mp he
  funext i
  fin_cases i
  · exact congrFun (congrFun hm 0) 0
  · exact congrFun (congrFun hm 0) 1
  · exact congrFun (congrFun hm 0) 3
  · exact congrFun (congrFun hm 1) 3
  exact congrFun (congrFun hm 2) 2

theorem nine_bound : Presentation.fiberDimension (discrete 9) ≤ 11 := by
  have he := presentation_dim (surj_of_orbit repeated_nine) repeated_nine
  have hl := LinearMap.finrank_le_finrank_of_injective five_injective
  rw [show finrank ℂ (Vec 5) = 5 by simp [Vec]] at hl
  omega

end FiniteHilbert.Segre.Four
