import FiniteHilbert.SevenCurve

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {s : ℕ} (B : FrameAt s)

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1600

/- A polynomial family for each cover. For short tails only indices other than 11 are used. -/
open ScalarCurve in
theorem step (hs : s+5 ≠ 6) (i j : Fin 14) (hi : s+5 = 5 → i ≠ 11)
    (h : j ∈ Fixed.f7long.children i) : Degenerates (table B i) (table B j) := by
  have hc : ∀ p q, q ∈ Fixed.f7long.children p →
      p = 0 ∧ q = 1 ∨ p = 0 ∧ q = 2 ∨ p = 0 ∧ q = 3 ∨
      p = 1 ∧ q = 4 ∨ p = 1 ∧ q = 7 ∨ p = 2 ∧ q = 5 ∨
      p = 2 ∧ q = 7 ∨ p = 3 ∧ q = 4 ∨ p = 3 ∧ q = 5 ∨
      p = 3 ∧ q = 6 ∨ p = 4 ∧ q = 8 ∨ p = 4 ∧ q = 10 ∨
      p = 5 ∧ q = 9 ∨ p = 5 ∧ q = 10 ∨ p = 6 ∧ q = 8 ∨
      p = 6 ∧ q = 9 ∨ p = 6 ∧ q = 10 ∨ p = 7 ∧ q = 10 ∨
      p = 7 ∧ q = 11 ∨ p = 8 ∧ q = 12 ∨ p = 9 ∧ q = 12 ∨
      p = 10 ∧ q = 12 ∨ p = 11 ∧ q = 12 ∨ p = 12 ∧ q = 13 := by decide
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine arc B hs hi (fun t ↦ ⟨t,0,1,1,0,0,0⟩)
      ⟨param,const 0,const 1,const 1,const 0,const 0,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,1,t,1,0,0,0⟩)
      ⟨const 0,const 1,param,const 1,const 0,const 0,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,1,t,0,1,0⟩)
      ⟨const 1,const 0,const 1,param,const 0,const 1,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,0,1,t,0,1,0⟩)
      ⟨const 0,const 0,const 1,param,const 0,const 1,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,t^2,1,0,0,1⟩)
      ⟨const 1,param,param.pow 2,const 1,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,1,0,t,0,0,1⟩)
      ⟨const 0,const 1,const 0,param,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,0,1,0,0,1⟩)
      ⟨const 1,param,const 0,const 1,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨t,0,1,0,0,1,0⟩)
      ⟨param,const 0,const 1,const 0,const 0,const 1,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,1,t,0,0,0,1⟩)
      ⟨const 0,const 1,param,const 0,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,1,0,0,t,0⟩)
      ⟨const 1,const 0,const 1,const 0,const 0,param,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,0,1,0,0,t,0⟩)
      ⟨const 0,const 0,const 1,const 0,const 0,param,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,t^2,0,0,0,1⟩)
      ⟨const 1,param,param.pow 2,const 0,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,1,0,0,0,0,t⟩)
      ⟨const 0,const 1,const 0,const 0,const 0,const 0,param⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,0,0,0,0,1⟩)
      ⟨const 1,param,const 0,const 0,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨t,0,1,0,0,0,0⟩)
      ⟨param,const 0,const 1,const 0,const 0,const 0,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨0,1,t,0,0,0,0⟩)
      ⟨const 0,const 1,param,const 0,const 0,const 0,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,t,0,0,0,1⟩)
      ⟨const 1,const 0,param,const 0,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,0,t,0,0,1⟩)
      ⟨const 1,const 0,const 0,param,const 0,const 0,const 1⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,0,1,0,0,t⟩)
      ⟨const 1,const 0,const 0,const 1,const 0,const 0,param⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,t^2,0,0,1,t⟩)
      ⟨const 1,param,param.pow 2,const 0,const 0,const 1,param⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,t,0,0,0,1,0⟩)
      ⟨const 1,param,const 0,const 0,const 0,const 1,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,0,0,0,1,t⟩)
      ⟨const 1,const 0,const 0,const 0,const 0,const 1,param⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,0,t,0,1,0⟩)
      ⟨const 1,const 0,const 0,param,const 0,const 1,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]
  · refine arc B hs hi (fun t ↦ ⟨1,0,0,0,0,t,0⟩)
      ⟨const 1,const 0,const 0,const 0,const 0,param,const 0⟩ ?_ (by simp [rep,rowO,rowD,rowR])
    intro t ht
    simp [Valid,flags,rep,rowO,rowD,rowR,ht,Ne.symm ht,pow_two]

end FiniteHilbert.Seven
