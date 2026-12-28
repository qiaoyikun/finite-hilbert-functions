import FiniteHilbert.LongScalarClasses
import FiniteHilbert.BinaryLayers
import FiniteHilbert.TerminalChanges

/-!
# Linear parts of changes between adapted pairs are triangular
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

def Kills (A : LocalModel) (d : ℕ) (u : A.carrier) :=
  ∀ z ∈ maximal A ^ d, u*z = 0

theorem Adapted.kills (h : Adapted A x y d e) : Kills A d y := by
  intro z hz
  have he := Ideal.mul_mem_mul h.trans hz
  rwa [h.chain.annihilate,Ideal.mem_bot] at he

theorem linear_part (g : Gen A x y) {z : A.carrier} (hz : z ∈ maximal A) :
    ∃ a b : ℂ, z - (a • x + b • y) ∈ maximal A ^ 2 := by
  obtain ⟨u,v,rfl⟩ := g.write z hz
  obtain ⟨a,ha⟩ := A.sub_scalar_mem u
  obtain ⟨b,hb⟩ := A.sub_scalar_mem v
  refine ⟨a,b,?_⟩
  rw [sq,Algebra.smul_def,Algebra.smul_def,add_sub_add_comm,← sub_mul,← sub_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha g.left) (Ideal.mul_mem_mul hb g.right)

theorem linear_mem (g : Gen A x y) (a b : ℂ) : a • x + b • y ∈ maximal A := by
  rw [Algebra.smul_def,Algebra.smul_def]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ g.left) (Ideal.mul_mem_left _ _ g.right)

theorem transverse_part (hl : d < e) (h : Adapted A x y d e)
    {z : A.carrier} (hz : z ∈ maximal A) (hk : Kills A d z) :
    ∃ b : ℂ, z - b • y ∈ maximal A ^ 2 := by
  obtain ⟨a,b,ha⟩ := linear_part h.gen hz
  have hm : z - a • x ∈ transverse A x d ⊔ maximal A ^ 2 := by
    refine Submodule.mem_sup.mpr ⟨b • y,?_,_,ha,by abel⟩
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ h.trans
  have he : x^(e-1)*z = 0 := by
    rw [mul_comm]
    exact hk _ (Ideal.pow_le_pow_right (by omega : d ≤ e-1) (Ideal.pow_mem_pow h.gen.left _))
  have ht := h.chain.kill_tip hm
  rw [mul_sub,he,mul_smul_comm,← pow_succ,show e-1+1 = e by omega,zero_sub,neg_eq_zero,
    smul_eq_zero] at ht
  refine ⟨b,?_⟩
  rwa [ht.resolve_right h.chain.nonzero,zero_smul,zero_add] at ha

theorem top_change (hd : 2 ≤ d) (hl : d < e) (h : Presented A x y e d t)
    {a b : ℂ} (hx : X ∈ maximal A) (hu : X - (a • x + b • y) ∈ maximal A^2) :
    X^e = a^e • x^e := by
  have he := Terminal.power_difference hx (linear_mem h.gen a b) hu e
  rw [h.nil,Ideal.mem_bot,sub_eq_zero,Algebra.smul_def,Algebra.smul_def,
    top_expansion hd hl h,← map_pow,← Algebra.smul_def] at he
  exact he

theorem triangular (hd : 2 ≤ d) (hl : d < e) (ha : HasHilbert A (hilbert d e))
    (h : Presented A x y e d (rows t)) (g : Adapted A X Y d e) :
    ∃ a b c : ℂ, a ≠ 0 ∧ c ≠ 0 ∧ X - (a • x+b • y) ∈ maximal A^2 ∧
      Y - c • y ∈ maximal A^2 ∧ X^e = a^e • x^e := by
  obtain ⟨a,b,hu⟩ := linear_part h.gen g.gen.left
  obtain ⟨c,hv⟩ := transverse_part hl (adapted_of_presented hd hl ha h) g.gen.right g.kills
  have he := top_change hd hl h g.gen.left hu
  refine ⟨a,b,c,?_,?_,hu,hv,he⟩
  · rintro rfl
    rw [zero_pow (by omega : e ≠ 0),zero_smul] at he
    exact g.chain.nonzero he
  rintro rfl
  have hr : layerRank A 1 = 2 := (ha.2.2.2 1).trans (embDim_eq hd)
  rw [zero_smul,sub_zero] at hv
  exact Binary.primitive g.gen hr hv

end FiniteHilbert.LongScalar
