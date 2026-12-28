import FiniteHilbert.TernaryNormal
import FiniteHilbert.Fixed
import FiniteHilbert.TernaryModels

/-! Specializations between the ten ternary normal forms of F12. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module Filter
namespace FiniteHilbert.Twelve
open Spine

variable {e s : ℕ} {A : LocalModel} {a b c d u v w : ℂ}

private theorem root_inv {n : ℕ} (hn : 0 < n) (ha : a ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ t^n*a = 1 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hn
  exact ⟨t,fun h ↦ inv_ne_zero ha (by rw [← ht,h,zero_pow hn.ne']),by rw [ht,inv_mul_cancel₀ ha]⟩

theorem simple (h : Has A e a 0 c 0 u 0 0) (he : 4 ≤ e) (ha : a ≠ 0) (hc : c ≠ 0) :
    (rep (if u = 0 then 1 else 0)).Has A e := by
  obtain ⟨r,hr,hr'⟩ := root_inv (by decide : 0 < 3) ha
  obtain ⟨t,ht,ht'⟩ := root_inv (by decide : 0 < 2) (mul_ne_zero hr hc)
  have hh := ((h.scale hr).flip.scale ht).flip
  simp only [mul_zero,hr',ht'] at hh
  by_cases hu : u = 0
  · rw [if_pos hu]
    rw [hu,mul_zero] at hh
    exact hh
  rw [if_neg hu]
  exact scale_first hh he (mul_ne_zero (pow_ne_zero _ hr) hu)

theorem separate (h : Has A e 1 0 0 d 0 0 1) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (hd : d ≠ 0) : (rep 1).Has A e := by
  have hh := (h.flip.shift hn he (-1/d)).flip
  simp only [mul_zero,div_mul_cancel₀ _ hd,add_zero,add_neg_cancel] at hh
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 3)
  have hr0 : r ≠ 0 := fun h ↦ hd (by rw [← hr,h];norm_num)
  have h' := hh.scale hr0
  simp only [mul_zero,mul_one,hr] at h'
  have hg := (((h'.mix 1).flip.mix (-1/2))).flip
  have ht : Has A e (2*d) 0 (d/2) 0 0 0 0 := by
    convert hg using 1 <;> ring
  simpa only [if_pos rfl] using simple ht he (mul_ne_zero (by norm_num) hd) (div_ne_zero hd (by norm_num))

theorem repeated (h : Has A e 1 b 0 0 0 v w) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (hb : b ≠ 0) : (rep (if w = 0 then 3 else 2)).Has A e := by
  have hh := ((h.mix (-1/(3*b))).flip.scale (inv_ne_zero hb))
  have hz : 1 + 3*(-1/(3*b))*b = 0 := by field_simp
  simp only [mul_zero,add_zero,hz,inv_mul_cancel₀ hb] at hh
  have hp := polar hh hn he
  simp only [mul_zero,add_zero] at hp
  by_cases hw : w = 0
  · rw [if_pos hw]
    rw [hw,mul_zero] at hp
    exact hp
  rw [if_neg hw]
  exact scale_first hp he (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hw)

theorem triple_collapse (h : Has A e a 0 0 0 u v 0) (hn : maximal A^(e+1) = ⊥)
    (he : 4 ≤ e) (ha : a ≠ 0) : (rep (if v = 0 then 6 else 5)).Has A e := by
  obtain ⟨r,hr,hr'⟩ := root_inv (by decide : 0 < 3) ha
  have hh := h.scale hr
  simp only [mul_zero,hr'] at hh
  by_cases hv : v = 0
  · rw [if_pos hv]
    rw [hv,mul_zero] at hh
    exact cube_low hh hn he
  rw [if_neg hv]
  exact cube_mid hh hn he (mul_ne_zero hr hv)

abbrev FrameAt (s : ℕ) := BasisAt (s+4) (radicalDim (Ternary.F s))

theorem basis (s : ℕ) : Nonempty (FrameAt s) := by
  apply Spine.frame
  rw [show Fintype.card Side = 7 by decide]
  simp [radicalDim,Ternary.F,block,List.sum_replicate]
  omega

theorem nil (ha : HasHilbert A (Ternary.F s)) : maximal A^(s+4+1) = ⊥ := by
  rw [← Ternary.degree]
  exact ha.2.2.1

variable (B : FrameAt s)

def table (i : Fin 10) := law B (rep i)

theorem mem (C : Pair) : law B C ∈ X (Ternary.F s) := by
  have ht : f12 (Ternary.F s) = true := by
    simp [f12,Ternary.F,block,List.replicate_succ]
  have ha : Admissible (Ternary.F s) :=
    admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,ht]))
  obtain ⟨A,hA⟩ := ha.realizable
  obtain ⟨i,hi⟩ := normal hA
  have he : 4 ≤ s+4 := by omega
  obtain ⟨hw,_,_,hn,hr⟩ := ModelsLaw.mem_X (hi.models B hA (nil hA) he) hA
  refine ⟨hw,comm _ _,assoc B C he,?_,?_⟩
  · rwa [powers B C he,← powers B (rep i) he]
  intro t ht
  rw [powers B C he,← powers B (rep i) he,hr t ht]

theorem cover (β) (h : β ∈ X (Ternary.F s)) : ∃ i, β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨i,w⟩ := normal ha
  exact ⟨i,(isomorphic_iff_lawOrbit (w.models B ha (nil ha) (by omega)) hm).mp ⟨AlgEquiv.refl⟩⟩

theorem arc {i j : Fin 10} (D : ℂ → Pair) (hp : CoeffPoly ScalarCurve D)
    (ht : ∀ t, t ≠ 0 → ∀ {A}, maximal A^(s+4+1) = ⊥ →
      (D t).Has A (s+4) → (rep i).Has A (s+4)) (h0 : D 0 = rep j) :
    Degenerates (table B i) (table B j) := by
  unfold table
  rw [← h0]
  apply degenerates_of_curve (poly B hp) _ rfl
  intro t ht'
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ (mem B (D t))
  have w := ht t ht' (nil ha) (of_models B (by omega) hm)
  exact (isomorphic_iff_lawOrbit (w.models B ha (nil ha) (by omega)) hm).mp ⟨AlgEquiv.refl⟩


open ScalarCurve in
theorem step (i j : Fin 10) (h : j ∈ Fixed.f12.children i) :
    Degenerates (table B i) (table B j) := by
  have hc : ∀ p q, q ∈ Fixed.f12.children p →
      p = 0 ∧ q = 1 ∨ p = 0 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨
      p = 1 ∧ q = 4 ∨ p = 2 ∧ q = 3 ∨ p = 2 ∧ q = 4 ∨
      p = 3 ∧ q = 5 ∨ p = 4 ∧ q = 5 ∨ p = 5 ∧ q = 6 ∨
      p = 5 ∧ q = 7 ∨ p = 6 ∧ q = 8 ∨ p = 7 ∧ q = 8 ∨
      p = 8 ∧ q = 9 := by decide
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine arc B (fun t ↦ ⟨1,0,1,0,t,0,0⟩)
      ⟨const 1,const 0,const 1,const 0,param,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    exact scale_first h (by omega) ht
  · refine arc B (fun t ↦ ⟨t,0,1,0,1,0,0⟩)
      ⟨param,const 0,const 1,const 0,const 1,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_neg one_ne_zero] using simple h (by omega) ht one_ne_zero
  · refine arc B (fun t ↦ ⟨t,0,1,0,0,0,0⟩)
      ⟨param,const 0,const 1,const 0,const 0,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_pos rfl] using simple h (by omega) ht one_ne_zero
  · refine arc B (fun t ↦ ⟨1,0,0,t,0,0,1⟩)
      ⟨const 1,const 0,const 0,param,const 0,const 0,const 1⟩ ?_ rfl
    intro t ht A hn h
    exact separate h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨0,0,1,0,t,0,0⟩)
      ⟨const 0,const 0,const 1,const 0,param,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    exact scale_first h (by omega) ht
  · refine arc B (fun t ↦ ⟨1,t,0,0,0,0,1⟩)
      ⟨const 1,param,const 0,const 0,const 0,const 0,const 1⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_neg one_ne_zero] using repeated h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨1,t,0,0,0,1,0⟩)
      ⟨const 1,param,const 0,const 0,const 0,const 1,const 0⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_pos rfl] using repeated h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨1,0,0,0,0,1,t⟩)
      ⟨const 1,const 0,const 0,const 0,const 0,const 1,param⟩ ?_ rfl
    intro t ht A hn h
    exact cube_last h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨1,0,0,0,0,t,0⟩)
      ⟨const 1,const 0,const 0,const 0,const 0,param,const 0⟩ ?_ rfl
    intro t ht A hn h
    exact cube_mid h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨t,0,0,0,0,1,0⟩)
      ⟨param,const 0,const 0,const 0,const 0,const 1,const 0⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_neg one_ne_zero] using triple_collapse h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨t,0,0,0,1,0,0⟩)
      ⟨param,const 0,const 0,const 0,const 1,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    simpa only [if_pos rfl] using triple_collapse h hn (by omega) ht
  · refine arc B (fun t ↦ ⟨0,0,0,0,1,t,0⟩)
      ⟨const 0,const 0,const 0,const 0,const 1,param,const 0⟩ ?_ rfl
    intro t ht A hn h
    exact zero_cross h (by omega) ht
  · refine arc B (fun t ↦ ⟨0,0,0,0,t,0,0⟩)
      ⟨const 0,const 0,const 0,const 0,param,const 0,const 0⟩ ?_ rfl
    intro t ht A hn h
    exact zero_single h (by omega) ht

end FiniteHilbert.Twelve
