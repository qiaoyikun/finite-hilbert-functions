import FiniteHilbert.NineTests
import FiniteHilbert.NineImages

/-! The independent conditions at R₂ and S₁ are bounded by 2e+4 and 2e+3. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Spine Variation

variable {s : ℕ} (B : FrameAt s)

theorem second_bound (i : Fin 18) {t m : Powers 3} (ht : t ≠ 0) (hw : word B i t = W B)
    (hd : degree m = 2) (hm : word B i m = 0) :
    finrank ℂ (range ((chart B i ht hw).residual m)) ≤ s+3 := by
  apply le_trans _ (second_dim B i).le
  exact residual_bound B i ht hw (reach _ _ (by omega)) (.inl hm)
    fun u ↦ ((words B i).filtration u (by omega : 1 < degree m)).2

theorem R_squares :
    finrank ℂ (range ((R_chart B).residual ![0,2,0])) ≤ 2 ∧
    finrank ℂ (range ((R_chart B).residual ![0,0,2])) ≤ 2 := by
  constructor
  · apply le_trans _ (plane_dim B)
    refine residual_bound _ _ _ _ (plane_X B) (.inr (by simp [word_yy,prod,rep])) ?_
    intro u
    rw [vary_coords _ _ _ (by decide)]
    norm_num [(letters B 0).2.1]
    exact in_plane B 0 (.inl rfl) .y _
  apply le_trans _ (plane_dim B)
  refine residual_bound _ _ _ _ (plane_X B) (.inr (by simp [word_zz,prod,rep])) ?_
  intro u
  rw [vary_coords _ _ _ (by decide)]
  norm_num [(letters B 0).2.2]
  exact in_plane B 0 (.inl rfl) .z _

theorem R_upper : finrank ℂ (range (R_chart B).test) ≤ 2*(s+3)+4 := by
  apply ((R_chart B).upper (R_system B) (R_test B)).trans
  rw [two_mul]
  apply (rank_prod_le _ _).trans
  refine Nat.add_le_add ((rank_prod_le _ _).trans (Nat.add_le_add ?_ ?_))
    ((rank_prod_le _ _).trans (Nat.add_le_add (R_squares B).1 (R_squares B).2))
  · exact second_bound B _ _ _ (by rw [degree_three]) (by simp [word_xy,rep])
  exact second_bound B _ _ _ (by rw [degree_three]) (by simp [word_xz,rep])

theorem S_xz : finrank ℂ (range ((S_chart B).residual ![1,0,1])) ≤ s+2 := by
  apply le_trans _ (pure_dim B)
  have hx : X B ∈ pureSquare B := pure_square B (by omega)
  refine residual_bound _ _ _ _ hx (.inl (by simp [word_xz,rep])) ?_
  intro u
  rw [vary_coords _ _ _ (by decide)]
  norm_num [(letters B 1).1,(letters B 1).2.2]
  exact Submodule.add_mem _ (small_product B hx .z (by decide) _) (pure_product B _)

theorem S_yz : finrank ℂ (range ((S_chart B).residual ![0,1,1])) ≤ 2 := by
  apply le_trans _ (plane_dim B)
  refine residual_bound _ _ _ _ (plane_X B) (.inl (by simp [word_yz,prod,rep])) ?_
  intro u
  rw [vary_coords _ _ _ (by decide)]
  norm_num [(letters B 1).2.1,(letters B 1).2.2]
  exact Submodule.add_mem _ (in_plane B 1 (.inr rfl) .z _) (in_plane B 1 (.inr rfl) .y _)

theorem S_high :
    finrank ℂ (range ((S_chart B).residual ![0,0,2])) ≤ 1 ∧
    finrank ℂ (range ((S_chart B).residual ![0,3,0])) ≤ 1 := by
  constructor <;> apply le_trans _ (line_dim B).le
  · refine residual_bound _ _ _ _ (line_X B) (.inr (by simp [word_zz,prod,rep])) ?_
    intro u
    rw [vary_coords _ _ _ (by decide)]
    norm_num [(letters B 1).2.2]
    exact small_product B (line_X B) .z (by decide) _
  refine residual_bound _ _ _ _ (line_X B) (.inr (cube_S B)) ?_
  intro u
  rw [vary_coords _ _ _ (by decide)]
  norm_num [S_word]
  exact small_product B (line_X B) .w (by decide) _

theorem S_upper : finrank ℂ (range (S_chart B).test) ≤ 2*(s+3)+3 := by
  apply ((S_chart B).upper (S_system B) (S_test B)).trans
  rw [show 2*(s+3)+3 = (s+3+(s+2))+(2+(1+1)) by omega]
  apply (rank_prod_le _ _).trans
  refine Nat.add_le_add ((rank_prod_le _ _).trans (Nat.add_le_add ?_ (S_xz B)))
    ((rank_prod_le _ _).trans (Nat.add_le_add (S_yz B)
      ((rank_prod_le _ _).trans (Nat.add_le_add (S_high B).1 (S_high B).2))))
  exact second_bound B _ _ _ (by rw [degree_three]) (by simp [word_xy,rep])

end FiniteHilbert.Nine
