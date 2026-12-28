import FiniteHilbert.DefectVariation
import FiniteHilbert.ScalarVariation

/-! The two smallest orbits on the ternary hypersurface chain. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Eleven
open Variation

variable (B : Frame)

def pureCube (a : ℂ) : Coeff := ⟨0,0,a,0,0⟩

theorem differential_apply (a : ℂ) (u : Images 3 (radicalDim H)) :
    differential B (pureCube a) u =
      a • ((3 : ℂ) • law B (pureCube a) (B .yy) (u 1)) -
      (2 : ℂ) • law B (pureCube a) (B .x) (u 0) := by
  have he : W B (pureCube a) 2 0 0 = a • W B (pureCube a) 0 3 0 := by
    simp [W,pureCube]
  have ht : (words B (pureCube a)).Agree u ![0,3,0] := agree_low B _ u (by decide) (by decide)
  rw [Variation.Chart.Agree,three_triple] at ht
  rw [differential,Variation.Chart.residual,sub_apply,flip_apply,three_triple,he,map_smul,ht,
    vary_three _ _ _ (by decide),vary_three _ _ _ (by decide)]
  norm_num
  rfl

def sources : Fin 5 → Key := ![.y,.z,.yy,.yz,.zz]
def targets : Fin 5 → Key := ![.xy,.xz,.xyy,.xyz,.xzz]

theorem product_at (a : ℂ) (i : Fin 5) :
    law B (pureCube a) (B .x) (B (sources i)) = B (targets i) := by
  rw [law_basis]
  fin_cases i <;> rfl

theorem five (a : ℂ) (i : Fin 5) :
    B (targets i) ∈ range (differential B (pureCube a)) := by
  refine ⟨![(-1/2 : ℂ) • B (sources i),0,0],?_⟩
  rw [differential_apply]
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_zero,smul_zero,map_smul,product_at]
  module

theorem rank_zero : finrank ℂ (range (differential B (pureCube 0))) = 5 := by
  have hi : Function.Injective targets := by
    have h : ∀ i j, targets i = targets j → i = j := by decide
    exact fun i j ↦ h i j
  refine le_antisymm ?_ (by simpa using Variation.Chart.basis_lower B targets hi (five B 0))
  let S := Submodule.span ℂ (Set.range (B ∘ targets))
  have hs : finrank ℂ S = 5 := by
    rw [show S = _ from rfl,finrank_span_eq_card (B.linearIndependent.comp _ hi),Fintype.card_fin]
  have hh (j : Key) : law B (pureCube 0) (B .x) (B j) ∈ S := by
    by_cases hj : ∃ i, sources i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [product_at]
      exact Submodule.subset_span ⟨i,rfl⟩
    have h : xp j = 1 ∨ size j = 3 := by
      have hh : ∀ k, (¬∃ i, sources i = k) → xp k = 1 ∨ size k = 3 := by decide
      exact hh j hj
    rw [law_basis]
    rcases h with h|h
    · simp [W,show xp .x = 1 from rfl,h,pureCube]
    unfold size at h
    rw [W_stop B _ (by change 3 < 1+xp j+(0+yp j)+(0+zp j); omega)]
    exact Submodule.zero_mem _
  apply le_trans (rank_bound _ S ?_) hs.le
  intro u
  rw [differential_apply,zero_smul,zero_sub]
  exact S.neg_mem (S.smul_mem _ (basis_image B _ hh _))

theorem rank_one_lower : 7 ≤ finrank ℂ (range (differential B (pureCube 1))) := by
  let f : Fin 7 → Key := ![.xy,.xz,.xyy,.xyz,.xzz,.yyy,.yyz]
  have hi : Function.Injective f := by
    have hh : ∀ i j, f i = f j → i = j := by unfold f; decide
    exact fun i j ↦ hh i j
  have hl (j : Fin 7) : f j = .yyy ∨ f j = .yyz ∨ ∃ i, targets i = f j := by
    have hh : ∀ j, f j = .yyy ∨ f j = .yyz ∨ ∃ i, targets i = f j := by unfold f; decide
    exact hh j
  rw [← Fintype.card_fin 7]
  apply Variation.Chart.basis_lower B f hi
  intro j
  rcases hl j with h|h|⟨i,h⟩
  · rw [h]
    refine ⟨![0,(1/3 : ℂ) • B .y,0],?_⟩
    have ht : law B (pureCube 1) (B .yy) (B .y) = B .yyy := by rw [law_basis]; rfl
    rw [differential_apply]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_zero,smul_zero,map_smul,ht]
    module
  · rw [h]
    refine ⟨![0,(1/3 : ℂ) • B .z,0],?_⟩
    have ht : law B (pureCube 1) (B .yy) (B .z) = B .yyz := by rw [law_basis]; rfl
    rw [differential_apply]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_zero,smul_zero,map_smul,ht]
    module
  rw [← h]
  exact five B 1 i

end FiniteHilbert.Eleven
