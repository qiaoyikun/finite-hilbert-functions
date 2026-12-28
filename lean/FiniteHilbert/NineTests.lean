import FiniteHilbert.NineVariation

/-! Four or five relations suffice at the two maximal vertices of F9. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Spine Variation

variable {s : ℕ} (B : FrameAt s)

def R_system := (((R_chart B).residual ![1,1,0]).prod ((R_chart B).residual ![1,0,1])).prod
  (((R_chart B).residual ![0,2,0]).prod ((R_chart B).residual ![0,0,2]))

def S_system := (((S_chart B).residual ![1,1,0]).prod ((S_chart B).residual ![1,0,1])).prod
  (((S_chart B).residual ![0,1,1]).prod (((S_chart B).residual ![0,0,2]).prod ((S_chart B).residual ![0,3,0])))

theorem R_test (u : Images 3 (dim s)) (h : R_system B u = 0) :
    ∀ m, m ≠ 0 → (R_chart B).Agree u m := by
  simp only [R_system,prod_apply,Pi.prod,Prod.mk_eq_zero,Chart.residual_zero] at h
  obtain ⟨⟨hxy,hxz⟩,hyy,hzz⟩ := h
  rw [triple_forall]
  intro p q r hp
  by_cases hy : 2 ≤ q
  · exact above_X B 0 _ _ (triple_ne (by decide)) hyy (by simp [word_yy,prod,rep])
      (triple_le (by omega) hy (by omega))
  by_cases hz : 2 ≤ r
  · exact above_X B 0 _ _ (triple_ne (by decide)) hzz (by simp [word_zz,prod,rep])
      (triple_le (by omega) (by omega) hz)
  by_cases hm : 1 ≤ p ∧ 1 ≤ q
  · exact (R_chart B).agree_zero (triple_ne (by decide)) hxy (by simp [word_xy,rep])
      (triple_le hm.1 hm.2 (by omega))
  by_cases hn : 1 ≤ p ∧ 1 ≤ r
  · exact (R_chart B).agree_zero (triple_ne (by decide)) hxz (by simp [word_xz,rep])
      (triple_le hn.1 (by omega) hn.2)
  rcases (by omega : q = 0 ∧ r = 0 ∨ p = 0 ∧ q = 1 ∧ r = 0 ∨
      p = 0 ∧ q = 0 ∧ r = 1 ∨ p = 0 ∧ q = 1 ∧ r = 1) with
    ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact pure_agree B 0 _ _ u hp
  · exact (R_chart B).agree_label u (.inr .y)
  · exact (R_chart B).agree_label u (.inr .z)
  exact (R_chart B).agree_label u (.inr .w)

theorem S_test (u : Images 3 (dim s)) (h : S_system B u = 0) :
    ∀ m, m ≠ 0 → (S_chart B).Agree u m := by
  simp only [S_system,prod_apply,Pi.prod,Prod.mk_eq_zero,Chart.residual_zero] at h
  obtain ⟨⟨hxy,hxz⟩,hyz,hzz,hyyy⟩ := h
  rw [triple_forall]
  intro p q r hp
  by_cases hy : 3 ≤ q
  · exact above_X B 1 _ _ (triple_ne (by decide)) hyyy (cube_S B)
      (triple_le (by omega) hy (by omega))
  by_cases hz : 2 ≤ r
  · exact above_X B 1 _ _ (triple_ne (by decide)) hzz (by simp [word_zz,prod,rep])
      (triple_le (by omega) (by omega) hz)
  by_cases hm : 1 ≤ p ∧ 1 ≤ q
  · exact (S_chart B).agree_zero (triple_ne (by decide)) hxy (by simp [word_xy,rep])
      (triple_le hm.1 hm.2 (by omega))
  by_cases hn : 1 ≤ p ∧ 1 ≤ r
  · exact (S_chart B).agree_zero (triple_ne (by decide)) hxz (by simp [word_xz,rep])
      (triple_le hn.1 (by omega) hn.2)
  by_cases hl : 1 ≤ q ∧ 1 ≤ r
  · exact (S_chart B).agree_zero (triple_ne (by decide)) hyz (by simp [word_yz,prod,rep])
      (triple_le (by omega) hl.1 hl.2)
  rcases (by omega : q = 0 ∧ r = 0 ∨ p = 0 ∧ q = 1 ∧ r = 0 ∨
      p = 0 ∧ q = 0 ∧ r = 1 ∨ p = 0 ∧ q = 2 ∧ r = 0) with
    ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact pure_agree B 1 _ _ u hp
  · exact (S_chart B).agree_label u (.inr .y)
  · exact (S_chart B).agree_label u (.inr .z)
  exact (S_chart B).agree_label u (.inr .w)

end FiniteHilbert.Nine
