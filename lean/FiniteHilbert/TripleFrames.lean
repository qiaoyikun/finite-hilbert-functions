import FiniteHilbert.TripleChain

/-! Explicit bases of the three moving coordinates. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open Matrix ScalarCurve

variable {a b c d t : ℂ}

theorem tri_double (ht : t ≠ 0) (d : ℂ) :
    Fits (tri 0 0 t d) [(0,2),(t,1),(d,1)] := by
  refine tri_frame (chains211 0 t d)
    !![1,0,1,0; 0,1,t,0; 0,0,t^2,0; 0,0,0,1] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [Matrix.det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,ht]
  intro x
  funext i
  fin_cases i <;> simp [triStep,chain211,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem tri_simple (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : ℂ) :
    Fits (tri a b c d) [(a,1),(b,1),(c,1),(d,1)] := by
  refine tri_frame (chains1111 a b c d)
    !![1,1,1,0; 0,b-a,c-a,0; 0,0,(c-a)*(c-b),0; 0,0,0,1] ?_ ?_
  · rw [det_succ_column_zero,Fin.sum_univ_four]
    simp [Matrix.det_fin_three,Fin.succAbove,Fin.castSucc,Fin.succ,
      sub_ne_zero.mpr hab.symm,sub_ne_zero.mpr hac.symm,sub_ne_zero.mpr hbc.symm]
  intro x
  funext i
  fin_cases i <;> simp [triStep,chain1111,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

end FiniteHilbert.Segre.Four
