import FiniteHilbert.TenCurve

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

open Fixed FiniteHilbert.Ternary

variable {p k m n : ℕ}

open ScalarCurve

set_option maxHeartbeats 1600000 in
theorem horizontal (hp : 2 ≤ p) (hu : p ≤ k) (hk : 3 ≤ k) :
    Family k (ordinary p 0) (ordinary p 1) ∧
    Family k (ordinary p 1) (ordinary p 2) ∧
    Family k (ordinary p 1) (ordinary p 3) ∧
    Family k (ordinary p 2) (ordinary p 4) ∧
    Family k (ordinary p 3) (ordinary p 4) ∧
    Family k (ordinary p 4) (ordinary p 5) := by
  refine ⟨⟨fun t ↦ ⟨p,1,0,0,1,1,headRoot p+t⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 0,const 1,const 1,(const (headRoot p)).add param⟩,by simp [ordinary,row],?_⟩,
    ⟨fun t ↦ ⟨p,1,0,0,t,1,headRoot p⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 0,param,const 1,const (headRoot p)⟩,by simp [ordinary,row],?_⟩,
    ⟨fun t ↦ ⟨p,1,0,0,1,t,headRoot p*t⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 0,const 1,param,(const (headRoot p)).mul param⟩,by simp [ordinary,row],?_⟩,
    ⟨fun t ↦ ⟨p,1,0,1,headRoot p,t,headRoot p*t⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 1,const (headRoot p),param,(const (headRoot p)).mul param⟩,by simp [ordinary,row],?_⟩,
    ⟨fun t ↦ ⟨p,1,0,1,headRoot p+t,0,0⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 1,(const (headRoot p)).add param,const 0,const 0⟩,by simp [ordinary,row],?_⟩,
    ⟨fun t ↦ ⟨p,1,0,t,headRoot p*t,0,0⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,param,(const (headRoot p)).mul param,const 0,const 0⟩,by simp [ordinary,row],?_⟩⟩
  all_goals
    rintro t ⟨ht,ht₂,ht₁⟩
    have hs : (1+t)^2 - 1 ≠ 0 := by
      rw [show (1+t)^2-1=t*(t+2) by ring]
      exact mul_ne_zero ht ht₂
    have h₁ : 2 ≤ k := by omega
    have h₂ : (2:ℕ) ≠ k := by omega
    by_cases he : p = 2 <;>
      norm_num [Same,Valid,ordinary,row,headRoot,he,hp,hu,h₁,h₂,
        flags,Data.null,Data.aligned,Data.trivial,Data.det,Data.M,Data.N,Data.quad,
        normQ,wedge,ht,ht₁,hs,sub_ne_zero.mpr ht₁]

set_option maxHeartbeats 1600000 in
theorem extra (hk : 3 ≤ k) :
    Family k (last k 0) (last k 2) ∧
    Family k (last k 2) (last k 3) ∧
    Family k (last k 3) (last k 6) ∧
    Family k (last k 5) (last k 8) ∧
    Family k (last k 6) (last k 8) ∧
    Family k (last k 7) (last k 9) ∧
    Family k (last k 8) (last k 9) := by
  refine ⟨⟨fun t ↦ ⟨k,t,0,0,0,0,1⟩,
    ⟨fun _ ↦ rfl,param,const 0,const 0,const 0,const 0,const 1⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,1,0,0,t,1,t^2⟩,
    ⟨fun _ ↦ rfl,const 1,const 0,const 0,param,const 1,param.pow 2⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,t,0,0,0,1,0⟩,
    ⟨fun _ ↦ rfl,param,const 0,const 0,const 0,const 1,const 0⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,t,0,1,0,0,0⟩,
    ⟨fun _ ↦ rfl,param,const 0,const 1,const 0,const 0,const 0⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,0,0,1,0,t,0⟩,
    ⟨fun _ ↦ rfl,const 0,const 0,const 1,const 0,param,const 0⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,t,0,0,0,0,0⟩,
    ⟨fun _ ↦ rfl,param,const 0,const 0,const 0,const 0,const 0⟩,by simp [last,row],?_⟩,
    ⟨fun t ↦ ⟨k,0,0,t,0,0,0⟩,
    ⟨fun _ ↦ rfl,const 0,const 0,param,const 0,const 0,const 0⟩,by simp [last,row],?_⟩⟩
  all_goals
    rintro t ⟨ht,-,-⟩
    norm_num [Same,Valid,last,row,show k ≠ 2 by omega,show 2 ≤ k by omega,
      flags,Data.null,Data.aligned,Data.trivial,Data.det,Data.M,Data.N,Data.quad,
      normQ,wedge,ht,pow_two]


theorem body_step (hp : 2 ≤ p) (hu : p ≤ k) (hk : 3 ≤ k) (i j : Fin 6)
    (h : j ∈ body.children i) : Family k (ordinary p i) (ordinary p j) := by
  obtain ⟨h01,h12,h13,h24,h34,h45⟩ := horizontal hp hu hk
  fin_cases i <;> simp [body] at h <;> rcases h with rfl|rfl <;> assumption

theorem last_step (hk : 3 ≤ k) (i j : Fin 10) (h : j ∈ terminal.children i) :
    Family k (last k i) (last k j) := by
  obtain ⟨h01,h13,h14,h35,h45,h57⟩ := horizontal (by omega : 2 ≤ k) le_rfl hk
  obtain ⟨h02,h23,h36,h58,h68,h79,h89⟩ := extra hk
  have index (a b : Fin 6) (h : Family k (ordinary k a) (ordinary k b)) :
      Family k (last k (lastIndex a)) (last k (lastIndex b)) := by
    rwa [lastIndex_eq hk,lastIndex_eq hk]
  replace h01 := index _ _ h01
  replace h13 := index _ _ h13
  replace h14 := index _ _ h14
  replace h35 := index _ _ h35
  replace h45 := index _ _ h45
  replace h57 := index _ _ h57
  fin_cases i <;> simp [terminal] at h <;> rcases h with rfl|rfl <;> assumption

end FiniteHilbert.Ten
