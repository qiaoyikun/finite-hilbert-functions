import FiniteHilbert.NineVariation

/-! The subspaces reached by differentiation at the two maximal F9 laws. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Spine Variation

variable {s : ℕ} (B : FrameAt s) (i : Fin 18)

def lineX := Submodule.span ℂ ({X B} : Set (Vec (dim s)))
def planeWX := Submodule.span ℂ (Set.range ![W B,X B])
def pureSquare := Submodule.span ℂ (Set.range fun j : Fin (s+2) ↦ P B (j.val+2))

theorem line_dim : finrank ℂ (lineX B) = 1 := finrank_span_singleton (P_ne B (by omega))

theorem plane_dim : finrank ℂ (planeWX B) ≤ 2 := by
  simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℂ) ![W B,X B]

theorem pure_dim : finrank ℂ (pureSquare B) ≤ s+2 := by
  simpa only [Fintype.card_fin] using
    finrank_range_le_card (R := ℂ) (fun j : Fin (s+2) ↦ P B (j.val+2))

theorem line_X : X B ∈ lineX B := Submodule.mem_span_singleton_self _
theorem plane_W : W B ∈ planeWX B := Submodule.subset_span ⟨0,rfl⟩
theorem plane_X : X B ∈ planeWX B := Submodule.subset_span ⟨1,rfl⟩

theorem pure_square {p : ℕ} (h : 2 ≤ p) : P B p ∈ pureSquare B := by
  by_cases h' : p ≤ s+3
  · exact Submodule.subset_span ⟨⟨p-2,by omega⟩,congrArg (P B) (Nat.sub_add_cancel h)⟩
  rw [P_stop B (by omega)]
  exact Submodule.zero_mem _

variable {U : Submodule ℂ (Vec (dim s))}

theorem penultimate (hx : X B ∈ U) (v : Vec (dim s)) :
    table B i (P B (s+2)) v ∈ U := by
  apply basis_image B _ _ v
  rintro (j|j)
  · rw [← P_basis,table,mul_P B _ (by omega) (by omega)]
    by_cases he : j.val = 0
    · rw [he]; exact hx
    rw [P_stop B (by omega)]
    exact U.zero_mem
  rw [table,P_kill _ _ (by omega) (by omega)]
  exact U.zero_mem

theorem side_image (a : Side) (ha : first (rep (s+3) i) a = 0)
    (h : ∀ b, prod B (rep (s+3) i) a b ∈ U) (v : Vec (dim s)) :
    table B i (B (.inr a)) v ∈ U := by
  apply basis_image B _ _ v
  rintro (j|j)
  · rw [← P_basis,table,comm,P_side B _ (by omega) (by omega)]
    simp [mixed,ha]
  rw [table,mul_side]
  exact h j

theorem in_plane (hi : i = 0 ∨ i = 1) (a : Side) (v : Vec (dim s)) :
    table B i (B (.inr a)) v ∈ planeWX B := by
  refine side_image B i a ?_ ?_ v
  · rcases hi with rfl|rfl <;> cases a <;> rfl
  intro b
  rcases hi with rfl|rfl <;> cases a <;> cases b <;> simp [prod,rep,plane_W,plane_X]

theorem small_product (hx : X B ∈ U) (a : Side) (ha : a ≠ .y) (v : Vec (dim s)) :
    table B 1 (B (.inr a)) v ∈ U := by
  refine side_image B 1 a ?_ ?_ v
  · cases a <;> rfl
  intro b
  cases a <;> cases b <;> simp_all [prod,rep]

theorem pure_product (v : Vec (dim s)) : table B 1 (P B 1) v ∈ pureSquare B := by
  apply basis_image B _ _ v
  rintro (j|j)
  · rw [← P_basis,table,mul_P B _ (by decide) (by omega)]
    exact pure_square B (by omega)
  rw [table,P_side B _ (by omega) (by decide)]
  cases j <;> simp [mixed,first,rep]

theorem last_image (hx : X B ∈ U) (u : Images 3 (dim s)) :
    vary (table B i) (word B i) ![s+3,0,0] u ∈ U := by
  rw [vary_coords _ _ _ (by omega)]
  simp only [Nat.cast_zero,zero_smul,add_zero,pure B i (by omega : 0 < s+3-1)]
  exact U.smul_mem _ (penultimate B i hx _)

theorem residual_bound {t m : Powers 3} (ht : t ≠ 0) (hw : word B i t = W B)
    (hx : X B ∈ U) (hm : word B i m = 0 ∨ word B i m = X B)
    (h : ∀ u, vary (table B i) (word B i) m u ∈ U) :
    finrank ℂ (range ((chart B i ht hw).residual m)) ≤ finrank ℂ U := by
  apply rank_bound
  intro u
  rw [Chart.residual,sub_apply,flip_apply]
  refine U.sub_mem ?_ (h u)
  rcases hm with hm|hm
  · rw [hm,map_zero]; exact U.zero_mem
  rw [hm,X,← pure B i (by omega : 0 < s+3),
    show (chart B i ht hw).extend u (word B i ![s+3,0,0]) = _ from
      pure_agree B i ht hw u (by omega)]
  exact last_image B i hx u

end FiniteHilbert.Nine
