import FiniteHilbert.MinorLaplace
import FiniteHilbert.FiveMinorPairs
import FiniteHilbert.MinorFullSpace
import FiniteHilbert.MinorZeroRows

/-! The four by four minors span precisely the quartics vanishing at infinity. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

private def slots4 (s : Bool) : Fin 4 → (Fin 4 → Fin 5) × (Fin 4 → Fin 5) :=
  if s then
    ![ (![2,1,3,4], ![1,2,3,4]),
       (![2,0,3,4], ![1,2,3,4]),
       (![1,0,3,4], ![1,2,3,4]),
       (![1,0,2,3], ![0,1,2,3]) ]
  else
    ![ (![1,0,2,4], ![0,1,2,4]),
       (![1,0,2,3], ![0,1,2,4]),
       (![0,1,3,4], ![0,1,3,4]),
       (![2,1,3,4], ![1,2,3,4]) ]

theorem mon4 (s : Bool) (i : Fin 4) : mon 4 i.val ∈ system (pair s) 4 := by
  suffices mon 4 i.val = block s (slots4 s i).1 (slots4 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots4,four_det,Matrix.det_fin_three,matrix] <;> first | left; ring | ring

theorem vanish (s : Bool) (F) (h : F ∈ system (pair s) 4) : F (point 0 1) = 0 := by
  let S : Finset (Fin 5) := if s then {0,1,2} else {1,3,4}
  refine zero_rows S ?_ ?_ F h
  · cases s <;> decide
  intro i hi j
  rw [pair,LinearPencil.eval_entry]
  cases s <;> fin_cases i <;> simp [S] at hi
  all_goals fin_cases j <;> rfl

theorem four (s : Bool) : system (pair s) 4 = initial 4 4 :=
  hyperplane (mon4 s) (vanish s)

end FiniteHilbert.Segre.Five.MinorExample
