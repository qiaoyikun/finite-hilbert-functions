import FiniteHilbert.NineCurve

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open ScalarCurve

attribute [local simp] Fits Valid rep flags Data.Empty Data.Tangent Data.Aligned Data.Null
  Data.Proportional Data.res Data.mix Data.δ Data.Δ Data.perp Special

theorem R2_R1 (e : ℕ) : Family e 0 2 := by
  refine family (fun t ↦ ⟨0,0,0,1,0,1,0,t,0⟩)
    ⟨const 0,const 0,const 0,const 1,const 0,const 1,const 0,param,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem R2_A2 (e : ℕ) : Family e 0 3 := by
  refine family (fun t ↦ ⟨0,1,1,0,t,0,0,1,0⟩)
    ⟨const 0,const 1,const 1,const 0,param,const 0,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem S1_S0 (e : ℕ) : Family e 1 5 := by
  refine family (fun t ↦ ⟨0,0,1,0,0,0,0,t,1⟩)
    ⟨const 0,const 0,const 1,const 0,const 0,const 0,const 0,param,const 1⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem S1_B2 (e : ℕ) : Family e 1 8 := by
  refine family (fun t ↦ ⟨0,0,1,0,0,0,0,1,t⟩)
    ⟨const 0,const 0,const 1,const 0,const 0,const 0,const 0,const 1,param⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem R1_R0 (e : ℕ) : Family e 2 6 := by
  refine family (fun t ↦ ⟨0,0,0,1,0,t,0,0,0⟩)
    ⟨const 0,const 0,const 0,const 1,const 0,param,const 0,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem R1_A1 (e : ℕ) : Family e 2 7 := by
  refine family (fun t ↦ ⟨0,1,1,t,0,0,1,0,0⟩)
    ⟨const 0,const 1,const 1,param,const 0,const 0,const 1,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']
  ring

theorem A2_A1 (e : ℕ) : Family e 3 7 := by
  refine family (fun t ↦ ⟨0,1,1,0,0,0,1,t,0⟩)
    ⟨const 0,const 1,const 1,const 0,const 0,const 0,const 1,param,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem A2_B2 (e : ℕ) : Family e 3 8 := by
  refine family (fun t ↦ ⟨0,t,1,0,0,0,0,1,0⟩)
    ⟨const 0,param,const 1,const 0,const 0,const 0,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem S0_B1 (e : ℕ) : Family e 5 12 := by
  refine family (fun t ↦ ⟨0,0,1,0,0,0,1,0,t⟩)
    ⟨const 0,const 0,const 1,const 0,const 0,const 0,const 1,const 0,param⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem R0_A0 (e : ℕ) : Family e 6 10 := by
  refine family (fun t ↦ ⟨0,1,1,0,t,0,0,0,0⟩)
    ⟨const 0,const 1,const 1,const 0,param,const 0,const 0,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem R0_Cg (e : ℕ) : Family e 6 11 := by
  refine family (fun t ↦ ⟨1,0,t,0,t,1,0,1,0⟩)
    ⟨const 1,const 0,param,const 0,param,const 1,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']
  ring

theorem A1_A0 (e : ℕ) : Family e 7 10 := by
  refine family (fun t ↦ ⟨0,1,1,0,0,0,t,0,0⟩)
    ⟨const 0,const 1,const 1,const 0,const 0,const 0,param,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem A1_Cg (e : ℕ) : Family e 7 11 := by
  refine ⟨fun t ↦ ⟨1,0,0,0,t,0,1,1,0⟩,
    ⟨const 1,const 0,const 0,const 0,param,const 0,const 1,const 1,const 0⟩,?_,?_⟩
  · norm_num
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem A1_B1 (e : ℕ) : Family e 7 12 := by
  refine family (fun t ↦ ⟨0,t,1,0,0,0,1,0,0⟩)
    ⟨const 0,param,const 1,const 0,const 0,const 0,const 1,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem B2_Cg (e : ℕ) : Family e 8 11 := by
  refine family (fun t ↦ ⟨1,0,t,0,0,1,0,1,0⟩)
    ⟨const 1,const 0,param,const 0,const 0,const 1,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem B2_B1 (e : ℕ) : Family e 8 12 := by
  refine family (fun t ↦ ⟨0,0,1,0,0,0,1,t,0⟩)
    ⟨const 0,const 0,const 1,const 0,const 0,const 0,const 1,param,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem A0_Ch (e : ℕ) : Family e 10 13 := by
  refine family (fun t ↦ ⟨1,0,0,0,t,0,0,1,0⟩)
    ⟨const 1,const 0,const 0,const 0,param,const 0,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem A0_B0 (e : ℕ) : Family e 10 14 := by
  refine family (fun t ↦ ⟨0,t,1,0,0,0,0,0,0⟩)
    ⟨const 0,param,const 1,const 0,const 0,const 0,const 0,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem Cg_Ch (e : ℕ) : Family e 11 13 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,t,0,1,0⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,param,const 0,const 1,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem Cg_Ct (e : ℕ) : Family e 11 15 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,0,1,t,0⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 0,const 1,param,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem B1_B0 (e : ℕ) : Family e 12 14 := by
  refine family (fun t ↦ ⟨0,0,1,0,0,0,t,0,0⟩)
    ⟨const 0,const 0,const 1,const 0,const 0,const 0,param,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem B1_Ct (e : ℕ) : Family e 12 15 := by
  refine family (fun t ↦ ⟨1,0,t,0,0,0,1,0,0⟩)
    ⟨const 1,const 0,param,const 0,const 0,const 0,const 1,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem Ch_Ca (e : ℕ) : Family e 13 16 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,1,t,t^2,0⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 1,param,param.pow 2,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem B0_Ca (e : ℕ) : Family e 14 16 := by
  refine family (fun t ↦ ⟨1,0,t,0,0,1,0,0,0⟩)
    ⟨const 1,const 0,param,const 0,const 0,const 1,const 0,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem Ct_Ca (e : ℕ) : Family e 15 16 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,1,t,0,0⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 1,param,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem Ca_C0 (e : ℕ) : Family e 16 17 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,t,0,0,0⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,param,const 0,const 0,const 0⟩ (by simp) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht']

theorem S1_D1_cubic (e : ℕ) (he : e = 3) : Family e 1 4 := by
  refine family (fun t ↦ ⟨-1,0,-2,0,0,0,0,1,1+t⟩)
    ⟨const (-1),const 0,const (-2),const 0,const 0,const 0,const 0,const 1,(const 1).add param⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]
  intro h
  exact ht (by linear_combination -h/4)

theorem S1_D1_long (e : ℕ) (he : e ≠ 3) : Family e 1 4 := by
  refine family (fun t ↦ ⟨1,0,t,0,0,0,0,1,1⟩)
    ⟨const 1,const 0,param,const 0,const 0,const 0,const 0,const 1,const 1⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

theorem D1_D0_cubic (e : ℕ) (he : e = 3) : Family e 4 9 := by
  refine family (fun t ↦ ⟨-1,0,-2,0,0,0,0,t,1⟩)
    ⟨const (-1),const 0,const (-2),const 0,const 0,const 0,const 0,param,const 1⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

theorem D1_D0_long (e : ℕ) (he : e ≠ 3) : Family e 4 9 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,0,0,t,1⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 0,const 0,param,const 1⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

theorem D1_Cg_cubic (e : ℕ) (he : e = 3) : Family e 4 11 := by
  refine family (fun t ↦ ⟨1,0,2*t,0,0,1,0,1,(-1)*t^2⟩)
    ⟨const 1,const 0,(const 2).mul param,const 0,const 0,const 1,const 0,const 1,(const (-1)).mul (param.pow 2)⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]
  ring

theorem D1_Cg_long (e : ℕ) (he : e ≠ 3) : Family e 4 11 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,1,0,1,t⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 1,const 0,const 1,param⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

theorem S0_D0_cubic (e : ℕ) (he : e = 3) : Family e 5 9 := by
  refine family (fun t ↦ ⟨-1,0,-2,0,0,0,0,0,1+t⟩)
    ⟨const (-1),const 0,const (-2),const 0,const 0,const 0,const 0,const 0,(const 1).add param⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]
  intro h
  exact ht (by linear_combination -h/4)

theorem S0_D0_long (e : ℕ) (he : e ≠ 3) : Family e 5 9 := by
  refine family (fun t ↦ ⟨1,0,t,0,0,0,0,0,1⟩)
    ⟨const 1,const 0,param,const 0,const 0,const 0,const 0,const 0,const 1⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

theorem D0_Ct_cubic (e : ℕ) (he : e = 3) : Family e 9 15 := by
  refine family (fun t ↦ ⟨1,0,2*t,0,0,0,1,0,(-1)*t^2⟩)
    ⟨const 1,const 0,(const 2).mul param,const 0,const 0,const 0,const 1,const 0,(const (-1)).mul (param.pow 2)⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]
  ring

theorem D0_Ct_long (e : ℕ) (he : e ≠ 3) : Family e 9 15 := by
  refine family (fun t ↦ ⟨1,0,0,0,0,0,1,0,t⟩)
    ⟨const 1,const 0,const 0,const 0,const 0,const 0,const 1,const 0,param⟩ (by simp [double,he]) ?_
  intro t ht ht'
  norm_num [ht,Ne.symm ht,ht',double,he]

end FiniteHilbert.Nine
