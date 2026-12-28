import FiniteHilbert.KroneckerBlockDefect
import FiniteHilbert.OrthogonalRelations

/-! Recover each singular multiplicity by taking discrete second differences. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

def excess (L : List ℕ) (j : ℕ) : ℕ := (L.map (fun k ↦ j-k)).sum

theorem excess_cons (L : List ℕ) (k j : ℕ) :
    excess (k :: L) j = j-k + excess L j := by simp [excess]

theorem total_defect (h : Compression.Decomposition A L H) (j : ℕ) :
    defect (tensor A) j = excess L j := by
  induction h with
  | done hr => exact regular_defect hr _
  | step hk _ ih =>
    rw [split_defect hk,block_defect,ih,excess_cons]

theorem second_difference (L : List ℕ) (k : ℕ) :
    excess L (k+1) + excess L (k-1) = 2 * excess L k + L.count k := by
  induction L with
  | nil => simp [excess]
  | cons i L ih =>
    simp only [excess_cons,List.count_cons]
    by_cases he : i = k
    · subst i
      simp
      omega
    simp [he,Ne.symm he]
    omega

theorem multiplicity (h : Compression.Decomposition A L H) (k : ℕ) :
    L.count k = defect (tensor A) (k+1) + defect (tensor A) (k-1) -
      2 * defect (tensor A) k := by
  simp only [total_defect h,second_difference,Nat.add_sub_cancel_left]

end FiniteHilbert.Segre.Kronecker
