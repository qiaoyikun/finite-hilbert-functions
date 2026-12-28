import FiniteHilbert.WeightPivot
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A computable canonical vector for weighted dilation, over any field of coefficients. -/
namespace FiniteHilbert.Weights

variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [DecidableEq L] {r i : ℕ} {c f : ℕ → K}


def coordinate (r : ℕ) (c : ℕ → K) (i : ℕ) : K :=
  let (g,b) := pivot c r
  c i / b^(i/g)

theorem pivot_map (φ : K →+* L) (c : ℕ → K) (r : ℕ) :
    pivot (φ ∘ c) r = ((pivot c r).1,φ (pivot c r).2) := by
  induction r with
  | zero => simp [pivot]
  | succ r ih =>
    simp only [pivot,ih,Function.comp_apply]
    by_cases h : c (r+1) = 0
    · simp [h]
    simp only [if_neg h,if_neg ((map_ne_zero_iff φ φ.injective).mpr h),map_mul,map_zpow₀]

theorem coordinate_map (φ : K →+* L) (r : ℕ) (c : ℕ → K) (i : ℕ) :
    coordinate r (φ ∘ c) i = φ (coordinate r c i) := by
  simp [coordinate,pivot_map]

theorem coordinate_scale {w : K} (hw : w ≠ 0)
    (h : ∀ i, i ≤ r → f i = w^i * c i) (hi : i ≤ r) :
    coordinate r f i = coordinate r c i := by
  simp only [coordinate,pivot_scale hw h,h i hi,mul_pow]
  by_cases he : c i = 0
  · simp [he]
  rw [← pow_mul,Nat.mul_div_cancel' (pivot_dvd hi he),mul_div_mul_left _ _ (pow_ne_zero _ hw)]

theorem coordinate_lift [IsAlgClosed K] (r : ℕ) (c : ℕ → K) :
    ∃ w : K, w ≠ 0 ∧ ∀ i, i ≤ r → coordinate r c i = w^i * c i := by
  rcases Nat.eq_zero_or_pos (pivot c r).1 with hg|hg
  · refine ⟨1,one_ne_zero,fun i _ ↦ ?_⟩
    simp [coordinate,hg]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (pivot c r).2 hg
  have hn : a ≠ 0 := by
    rintro rfl
    exact pivot_ne c r (ha.symm.trans (zero_pow hg.ne'))
  refine ⟨a⁻¹,inv_ne_zero hn,fun i hi ↦ ?_⟩
  by_cases he : c i = 0
  · simp [coordinate,he]
  simp only [coordinate,← ha,← pow_mul,Nat.mul_div_cancel' (pivot_dvd hi he),inv_pow,
    div_eq_mul_inv,mul_comm]


theorem coordinate_iff [IsAlgClosed K] :
    (∀ i, i ≤ r → coordinate r f i = coordinate r c i) ↔
      ∃ w : K, w ≠ 0 ∧ ∀ i, i ≤ r → f i = w^i * c i := by
  constructor
  · intro h
    obtain ⟨a,ha,hf⟩ := coordinate_lift r f
    obtain ⟨b,hb,hc⟩ := coordinate_lift r c
    refine ⟨b/a,div_ne_zero hb ha,fun i hi ↦ ?_⟩
    have hs := h i hi
    rw [hf i hi,hc i hi] at hs
    rw [div_pow,div_mul_eq_mul_div,← hs,mul_div_cancel_left₀ _ (pow_ne_zero _ ha)]
  rintro ⟨w,hw,h⟩ i hi
  exact coordinate_scale hw h hi

end FiniteHilbert.Weights
