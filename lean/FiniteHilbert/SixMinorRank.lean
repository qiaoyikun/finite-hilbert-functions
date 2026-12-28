import FiniteHilbert.SixMinorSmall
import FiniteHilbert.MinorLaplace
import FiniteHilbert.MinorCover

/-! All degree-four monomials occur. The first two rows and columns cover the support. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Six.MinorExample

private def slots4 (s : Bool) : Fin 5 → (Fin 4 → Fin 6) × (Fin 4 → Fin 6) :=
  if s then
    ![ (![0,1,2,4], ![0,1,2,4]),
       (![0,1,2,4], ![0,1,2,5]),
       (![0,1,2,4], ![0,1,3,5]),
       (![0,1,2,5], ![0,1,3,5]),
       (![0,1,3,5], ![0,1,3,5]) ]
  else
    ![ (![0,1,2,3], ![0,1,2,3]),
       (![0,1,2,3], ![0,1,2,4]),
       (![0,1,2,3], ![0,1,3,4]),
       (![0,1,2,4], ![0,1,3,4]),
       (![0,1,3,4], ![0,1,3,4]) ]

theorem mon4 (s : Bool) (i : Fin 5) : mon 4 i.val ∈ system (pair s) 4 := by
  suffices mon 4 i.val = block s (slots4 s i).1 (slots4 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots4,four_det,Matrix.det_fin_three,matrix] <;> ring

theorem four (s : Bool) : system (pair s) 4 = initial 4 5 := full (mon4 s)

theorem upper (s : Bool) (k : ℕ) (hk : 4 < k) : system (pair s) k = ⊥ := by
  let S : Finset (Fin 6) := {0,1}
  refine system_cover S S (by simpa [S] using hk) ?_
  intro i hi j hj
  rw [tensor_apply,mul_basis,entry]
  fin_cases i <;> simp [S] at hi
  all_goals fin_cases j <;> simp [S] at hj
  all_goals cases s <;> ext t <;> fin_cases t <;> simp [matrix]

end FiniteHilbert.Segre.Six.MinorExample
