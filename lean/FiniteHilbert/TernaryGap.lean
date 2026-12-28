import FiniteHilbert.TernaryBounds

/-!
# Two extra equations at the rank-one quadratic pair

At xy² = x^e, the images Dy = a y and Dz = b y satisfy both initial
equations. Their contributions to the remaining equations for xy² and
xyz recover 2a and b independently.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Twelve
open Spine Variation

variable {s : ℕ} (B : FrameAt s)

def axis := W B (rep 8) 0 1 0

def probe : ℂ × ℂ →ₗ[ℂ] Input s :=
  LinearMap.pi ![0,(LinearMap.fst ..).smulRight (axis B),(LinearMap.snd ..).smulRight (axis B)]

theorem probe_apply (z : ℂ × ℂ) :
    probe B z = ![0,z.1 • axis B,z.2 • axis B] := by
  funext i; fin_cases i <;> rfl

theorem probe_first (z : ℂ × ℂ) : probe B z ∈ ker (first B (rep 8)) := by
  have hx : law B (rep 8) (P B 2) (axis B) = 0 := by
    rw [axis,← W_pure B (rep 8),mul B _ (by omega) (by decide) (by decide),
      W_edge B _ (by decide) (by decide),show (rep 8).entry (0+1) (0+0) = 0 from rfl,zero_smul]
  rw [mem_ker,probe_apply,first_apply,map_smul,map_smul,hx,smul_zero,smul_zero]
  rfl

theorem probe_xy :
    law B (rep 8) (W B (rep 8) 1 1 0) (axis B) = P B (s+4) := by
  rw [axis,mul B _ (by omega) (by decide) (by decide),W_edge B _ (by decide) (by decide),
    show (rep 8).entry (1+1) (0+0) = 1 from rfl,one_smul]

theorem probe_xz :
    law B (rep 8) (W B (rep 8) 1 0 1) (axis B) = 0 := by
  rw [axis,mul B _ (by omega) (by decide) (by decide),W_edge B _ (by decide) (by decide),
    show (rep 8).entry (0+1) (1+0) = 0 from rfl,zero_smul]

theorem probe_rest (z : ℂ × ℂ) :
    rest B (rep 8) (probe B z) 0 = (2*z.1) • P B (s+4) ∧
    rest B (rep 8) (probe B z) 1 = z.2 • P B (s+4) := by
  change error B (rep 8) 2 0 _ = _ ∧ error B (rep 8) 1 1 _ = _
  have ht : rate B (rep 8) (s+4) 0 0 (probe B z) = 0 := by
    rw [rate,vary_three _ _ _ (by omega),probe_apply]
    simp
  rw [error,error,sub_apply,sub_apply,smul_apply,smul_apply,ht,smul_zero,smul_zero,
    sub_zero,sub_zero,rate,rate,vary_three _ _ _ (by decide),vary_three _ _ _ (by decide)]
  have h₀ : probe B z 0 = 0 := rfl
  have h₁ : probe B z 1 = z.1 • axis B := rfl
  have h₂ : probe B z 2 = z.2 • axis B := rfl
  norm_num [h₀,h₁,h₂,probe_xy,probe_xz,smul_smul]

theorem next_lower :
    2*(s+2)+2 ≤ finrank ℂ (range (relations B (rep 8))) := by
  have hi : Function.Injective ((rest B (rep 8)).comp (probe B)) := by
    intro z w he
    have h₁ := congrFun he 0
    have h₂ := congrFun he 1
    rw [comp_apply,comp_apply,(probe_rest B z).1,(probe_rest B w).1] at h₁
    rw [comp_apply,comp_apply,(probe_rest B z).2,(probe_rest B w).2] at h₂
    have hp := smul_left_injective ℂ (P_ne B (by omega))
    exact Prod.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (hp h₁)) (hp h₂)
  have hm : range ((rest B (rep 8)).comp (probe B)) ≤
      (ker (first B (rep 8))).map (rest B (rep 8)) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨probe B z,probe_first B z,rfl⟩
  have hd := Submodule.finrank_mono hm
  rw [finrank_range_of_inj hi,finrank_prod,finrank_self] at hd
  rw [relations,rank_prod,first_rank]
  omega

end FiniteHilbert.Twelve
