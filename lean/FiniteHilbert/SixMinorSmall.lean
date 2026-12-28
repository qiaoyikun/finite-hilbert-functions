import FiniteHilbert.SixMinorPairs
import FiniteHilbert.MinorFullSpace

/-! Concrete minors of the two singular pencils through size three. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Six.MinorExample

private def slots1 (s : Bool) : Fin 2 → (Fin 1 → Fin 6) × (Fin 1 → Fin 6) :=
  if s then
    ![ (![0], ![2]),
       (![0], ![3]) ]
  else
    ![ (![0], ![2]),
       (![0], ![3]) ]

theorem mon1 (s : Bool) (i : Fin 2) : mon 1 i.val ∈ system (pair s) 1 := by
  suffices mon 1 i.val = block s (slots1 s i).1 (slots1 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots1,matrix,Matrix.det_fin_one]

private def slots2 (s : Bool) : Fin 3 → (Fin 2 → Fin 6) × (Fin 2 → Fin 6) :=
  if s then
    ![ (![0,1], ![2,4]),
       (![0,1], ![2,5]),
       (![0,1], ![3,5]) ]
  else
    ![ (![0,1], ![2,3]),
       (![0,1], ![2,4]),
       (![0,1], ![3,4]) ]

theorem mon2 (s : Bool) (i : Fin 3) : mon 2 i.val ∈ system (pair s) 2 := by
  suffices mon 2 i.val = block s (slots2 s i).1 (slots2 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots2,matrix,Matrix.det_fin_two] <;> ring

private def slots3 (s : Bool) : Fin 4 → (Fin 3 → Fin 6) × (Fin 3 → Fin 6) :=
  if s then
    ![ (![0,1,2], ![0,2,4]),
       (![0,1,2], ![0,2,5]),
       (![0,1,2], ![0,3,5]),
       (![0,1,3], ![0,3,5]) ]
  else
    ![ (![0,1,2], ![0,2,3]),
       (![0,1,2], ![0,2,4]),
       (![0,1,2], ![0,3,4]),
       (![0,1,3], ![0,3,4]) ]

theorem mon3 (s : Bool) (i : Fin 4) : mon 3 i.val ∈ system (pair s) 3 := by
  suffices mon 3 i.val = block s (slots3 s i).1 (slots3 s i).2 by
    rw [this]; exact block_mem _ _ _
  apply form_ext
  intro x y
  rw [mon_point,block_eval]
  cases s <;> fin_cases i <;>
    simp [slots3,matrix,Matrix.det_fin_three] <;> ring

theorem lower (s : Bool) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    system (pair s) k = initial k (k+1) := by
  interval_cases k
  · exact full (mon1 s)
  · exact full (mon2 s)
  · exact full (mon3 s)

end FiniteHilbert.Segre.Six.MinorExample
