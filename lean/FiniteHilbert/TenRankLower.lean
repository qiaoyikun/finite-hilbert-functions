import FiniteHilbert.TenVariation

/-! The equations xz = y² = 0 impose at least 3(e−1) conditions at 00−. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Ten
open Variation

variable {n : ℕ} (B : FrameAt n)

def empty_xz := vary (law B (empty n)) (word B (empty n) (empty_p n)) ![1,0,1]
def empty_y : Input n →ₗ[ℂ] Vec (dim n) :=
  (law B (empty n) (Y B 1)).comp (LinearMap.proj 1)

theorem empty_xz_apply (v w : Vec (dim n)) :
    empty_xz B ![0,v,w] = law B (empty n) (P B 1) w := by
  rw [empty_xz,vary_coords _ _ _ (by decide)]
  norm_num [(letters B (empty n) (empty_p n)).1]
  rfl

theorem empty_first : 2*(n+2) ≤ finrank ℂ (range (empty_xz B)) := by
  apply le_trans (show 2*(n+2) ≤ finrank ℂ (Cut B 2) from (rank _ 0 B).ge)
  apply Submodule.finrank_mono
  apply cut_le
  · intro i _ hi _
    exact ⟨![0,0,P B (i-1)],by
      rw [empty_xz_apply,pp B _ (by decide) (by omega),Nat.add_sub_of_le (by omega : 1 ≤ i)]⟩
  · intro i _ hi _
    exact ⟨![0,0,Y B (i-1)],by
      rw [empty_xz_apply,py B _ (by decide) (by omega),Nat.add_sub_of_le (by omega : 1 ≤ i)]⟩
  omega

theorem empty_second : n+2 ≤ finrank ℂ ((ker (empty_xz B)).map (empty_y B)) := by
  let f : Fin (n+2) → Key (n+3) := fun j ↦ .inl (.inr j.succ)
  have hi : Function.Injective f := fun _ _ h ↦
    Fin.succ_injective _ (Sum.inr.inj (Sum.inl.inj h))
  apply le_trans (Fintype.card_fin (n+2)).ge
  apply Chart.basis_lower B f hi
  intro j
  refine ⟨![0,P B (j.val+1),0],mem_ker.mpr ?_,?_⟩
  · rw [empty_xz_apply,map_zero]
  change law B (empty n) (Y B 1) (P B (j.val+1)) = B (.inl (.inr j.succ))
  rw [yp B _ (by decide) (by omega),Nat.add_comm 1 (j.val+1)]
  exact Y_fin B j.succ

theorem empty_bound : 3*(n+2) ≤ finrank ℂ (range (emptyChart B).test) := by
  apply le_trans _ ((emptyChart B).lower ((empty_xz B).prod (empty_y B)) ?_)
  · rw [rank_prod]
    have := empty_first B
    have := empty_second B
    omega
  intro u hu
  have hx := hu _ (triple_ne (by decide : 0 < 1+0+1))
  have hy := hu _ (triple_ne (by decide : 0 < 0+2+0))
  rw [Chart.Agree,word_xz,map_zero] at hx
  rw [Chart.Agree,empty_yy,map_zero,vary_coords _ _ _ (by decide)] at hy
  simp only [Nat.cast_zero,zero_smul,zero_add,add_zero,Nat.cast_ofNat,
    (letters B (empty n) (empty_p n)).2.1] at hy
  exact Prod.ext hx.symm ((smul_eq_zero.mp hy.symm).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0))

end FiniteHilbert.Ten
