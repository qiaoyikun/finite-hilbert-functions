import FiniteHilbert.SixMinorPairs

/-! An invisible direction in one tensor and a left inverse for the other. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Six.MinorExample

theorem kernel : tensor (pair false) (basisVector 5) = 0 := by
  apply (Pi.basisFun ℂ (Fin 6)).ext
  intro j
  rw [Pi.basisFun_apply]
  change tensor (pair false) (basisVector 5) (basisVector j) = 0
  rw [tensor_apply,mul_basis,entry]
  ext i
  fin_cases i <;> fin_cases j <;> simp [matrix]

def reads : Fin 6 → Fin 6 × Fin 2 := ![(2,0),(4,0),(0,0),(0,1),(1,0),(1,1)]

theorem recover (x : Vec 6) (i : Fin 6) :
    tensor (pair true) x (basisVector (reads i).1) (reads i).2 = x i := by
  let f : Vec 6 →ₗ[ℂ] ℂ := (LinearMap.proj (reads i).2).comp
    ((tensor (pair true)).flip (basisVector (reads i).1))
  suffices f = LinearMap.proj i from DFunLike.congr_fun this x
  apply (Pi.basisFun ℂ (Fin 6)).ext
  intro j
  rw [Pi.basisFun_apply]
  change tensor (pair true) (basisVector j) (basisVector (reads i).1) (reads i).2 =
    basisVector j i
  rw [tensor_apply,mul_basis,entry]
  fin_cases i <;> fin_cases j <;> simp [matrix,reads,basisVector,Pi.single_apply]

theorem trivial (x : Vec 6) (hx : tensor (pair true) x = 0) : x = 0 := by
  funext i
  rw [← recover x i,hx]
  rfl

theorem inequivalent : ¬ TensorEquiv (pair false) (pair true) := by
  rintro ⟨w,u,v,h⟩
  have hz : tensor (pair true) (u (basisVector 5)) = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨t,rfl⟩ := v.surjective y
    rw [← h,kernel,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  have := (u.map_eq_zero_iff).mp (trivial _ hz)
  have hv := congrFun this 5
  simp [basisVector] at hv

end FiniteHilbert.Segre.Six.MinorExample
