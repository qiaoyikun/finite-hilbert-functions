import FiniteHilbert.SevenVariation
import FiniteHilbert.ScalarVariation

/-! The open and closed dimension bounds in F7. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Seven
open Variation Spine

variable {s p q : ℕ} (B : FrameAt s)

def lastWords : Fin 3 → Vec (radicalDim (F s)) := ![R B,P B (s+4),X B]
def lastSpace := Submodule.span ℂ (Set.range (lastWords B))

theorem last_mem (i : Fin 3) : lastWords B i ∈ lastSpace B :=
  Submodule.subset_span ⟨i,rfl⟩

theorem last_le : powerFromOne (law B (rep 0)) (s+3) ≤ lastSpace B := by
  rw [powers B _ (by omega) (valid_rep 0)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i|i,hi,rfl⟩
  · change s+3 ≤ i.val+1+0-1 at hi
    rw [SetLike.mem_coe,← P_basis B]
    rcases (by omega : i.val+1 = s+4 ∨ i.val+1 = s+5) with h|h
    · rw [h]; exact last_mem B 1
    rw [h]; exact last_mem B 2
  change s+3 ≤ wt (.inr i : Key (s+5)) at hi
  cases i <;> simp [wt,size,xp,yp] at hi

theorem mixed_last (hq : 0 < q) (hp : 3 ≤ p+q) : W B (rep 0) p q ∈ lastSpace B := by
  rcases (by omega : p+q = 3 ∨ p+q = 4 ∨ 4 < p+q) with h|h|h
  · rw [W_three B _ hq h]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (last_mem B 0))
      (Submodule.smul_mem _ _ (last_mem B 1))) (Submodule.smul_mem _ _ (last_mem B 2))
  · rw [W_four B _ hq h]
    exact Submodule.smul_mem _ _ (last_mem B 2)
  rw [W_stop B _ hq h]
  exact Submodule.zero_mem _

theorem product_last (hq : 0 < q) (hp : 2 ≤ p+q) (v : Vec (radicalDim (F s))) :
    law B (rep 0) (W B (rep 0) p q) v ∈ lastSpace B := by
  apply basis_image B _ _ v
  intro i
  have hi := (openChart B).positive i
  rw [← (openChart B).basis i,two,mul B _ (by omega) (by omega) (pair_pos hi)]
  exact mixed_last B (by omega) (by have := pair_pos hi; omega)

theorem mixed_bound :
    finrank ℂ (range ((openChart B).residual ![1,2])) ≤ 3 := by
  have hl : finrank ℂ (lastSpace B) ≤ 3 := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℂ) (lastWords B)
  refine (rank_bound _ (lastSpace B) ?_).trans hl
  intro u
  have h : (openChart B).Agree u ![s+4,0] := by
    have hi := (openChart B).agree_label u (.inl ⟨s+3,by omega⟩)
    exact hi
  rw [Chart.residual,sub_apply,flip_apply,two_pair,top_mixed]
  rw [Chart.Agree,two_pair] at h
  rw [h,vary_two _ _ _ (by omega : 2 ≤ 1+2)]
  apply Submodule.sub_mem
  · apply last_le B
    exact ((openChart B).filtration u (m := ![s+4,0]) (by rw [degree_two]; omega)).2
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (product_last B (by decide) (by decide) _)
  exact Submodule.smul_mem _ _ (product_last B (by decide) (by decide) _)

theorem cube_bound (hs : s+5 ≠ 6) :
    finrank ℂ (range ((openChart B).residual ![0,3])) ≤ s+4 := by
  have ht : finrank ℂ (powerFromOne (law B (rep 0)) 2) = s+4 := by
    rw [(mem B hs (valid_rep 0)).2.2.2.2 2 (by rw [last_degree]; omega)]
    simp [F,Binary.Seven.F,block,List.sum_replicate]
    omega
  apply le_trans (rank_bound _ _ ?_) ht.le
  intro u
  have h := first_agree B u
  rw [Chart.Agree,two_pair] at h
  rw [Chart.residual,sub_apply,flip_apply,two_pair,top_cube,h]
  exact Submodule.sub_mem _
    ((openChart B).filtration u (m := ![2,1]) (by rw [degree_two]; decide)).2
    ((openChart B).filtration u (m := ![0,3]) (by rw [degree_two]; decide)).2

theorem upper (hs : s+5 ≠ 6) : finrank ℂ (range (openChart B).test) ≤ s+7 := by
  rw [cubic_rank B hs,cubicErrors]
  apply (rank_prod_le _ _).trans
  have := cube_bound B hs
  have := mixed_bound B
  omega

theorem lower (hs : s+5 ≠ 6) : s+2 ≤ finrank ℂ (range (closedChart B).test) := by
  have hd : finrank ℂ (powerFromOne (law B (rep 13)) 3) = s+2 := by
    rw [(mem B hs (valid_rep 13)).2.2.2.2 3 (by rw [last_degree]; omega)]
    simp [F,Binary.Seven.F,block,List.sum_replicate]
    omega
  have hh : powerFromOne (law B (rep 13)) 3 ≤
      range ((closedChart B).residual ![3,1]) := by
    apply le_trans (tail B _ (by omega) (valid_rep 13)).span
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change 4 ≤ i at hi
    refine ⟨![0,-P B (i-3)],?_⟩
    rw [Chart.residual,sub_apply,flip_apply,two_pair,W_kill B _ (by decide) (by decide),
      map_zero,vary_two _ _ _ (by decide)]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,smul_zero,zero_add,
      Nat.cast_one,one_smul,Nat.sub_self,W_pure,map_neg,zero_sub,neg_neg]
    rw [mul_P B _ (by omega) (by decide) (by omega),Nat.add_sub_of_le (by omega : 3 ≤ i)]
  rw [← hd]
  apply (Submodule.finrank_mono hh).trans
  exact (closedChart B).lower _ fun _ h ↦
    (closedChart B).residual_zero.mpr (h _ (pair_ne (by decide)))

end FiniteHilbert.Seven
