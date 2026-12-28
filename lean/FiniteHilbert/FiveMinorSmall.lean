import FiniteHilbert.FiveMinorPairs
import FiniteHilbert.MinorFullSpace

/-! Explicit minors realising every monomial through order three in both pencils. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

private def slots1 (s : Bool) : Fin 2 → (Fin 1 → Fin 5) × (Fin 1 → Fin 5) :=
  if s then
    ![ (![1], ![2]),
       (![0], ![2]) ]
  else
    ![ (![0], ![1]),
       (![1], ![1]) ]

theorem mon1 (s : Bool) (i : Fin 2) : mon 1 i.val ∈ system (pair s) 1 := by
  suffices mon 1 i.val = block s (slots1 s i).1 (slots1 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots1,matrix,Matrix.det_fin_one]

private def slots2 (s : Bool) : Fin 3 → (Fin 2 → Fin 5) × (Fin 2 → Fin 5) :=
  if s then
    ![ (![1,3], ![2,3]),
       (![0,3], ![2,3]),
       (![1,0], ![1,2]) ]
  else
    ![ (![0,2], ![1,2]),
       (![0,3], ![1,4]),
       (![1,3], ![1,4]) ]

theorem mon2 (s : Bool) (i : Fin 3) : mon 2 i.val ∈ system (pair s) 2 := by
  suffices mon 2 i.val = block s (slots2 s i).1 (slots2 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots2,matrix,Matrix.det_fin_two] <;> ring

private def slots3 (s : Bool) : Fin 4 → (Fin 3 → Fin 5) × (Fin 3 → Fin 5) :=
  if s then
    ![ (![1,3,4], ![2,3,4]),
       (![0,3,4], ![2,3,4]),
       (![1,0,3], ![1,2,3]),
       (![1,0,2], ![0,1,2]) ]
  else
    ![ (![0,2,4], ![1,2,4]),
       (![0,2,3], ![1,2,4]),
       (![1,2,3], ![1,2,4]),
       (![3,1,4], ![1,3,4]) ]

theorem mon3 (s : Bool) (i : Fin 4) : mon 3 i.val ∈ system (pair s) 3 := by
  suffices mon 3 i.val = block s (slots3 s i).1 (slots3 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots3,matrix,Matrix.det_fin_three] <;> first | left; ring | ring

theorem lower (s : Bool) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    system (pair s) k = initial k (k+1) := by
  interval_cases k
  · exact full (mon1 s)
  · exact full (mon2 s)
  · exact full (mon3 s)

end FiniteHilbert.Segre.Five.MinorExample
