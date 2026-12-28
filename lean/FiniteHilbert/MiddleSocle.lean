import FiniteHilbert.MiddleRules
import FiniteHilbert.StringSubspaces

/-! The socle prevents every arrow from the lower chain to the upper one. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Binary.Middle
open TwoStrings

variable {a k l : ℕ} (B : Upper a) (C : Lower a)

theorem upper_ann (ha : 2 ≤ a) (hk : 2 ≤ k) : annDim (law B (single k)) < 2 := by
  let β := law B (single k)
  have hr : cut B 1 1 ≤ LinearMap.range (β (P B 0)) := by
    apply cut_le B (single k)
    · intro i hi _
      exact ⟨P B (i-1),by
        change law _ _ _ _ = _
        rw [pp,Nat.zero_add,Nat.sub_add_cancel hi]⟩
    · intro i hi _
      exact ⟨TwoStrings.Y B (single k) (i-1),by
        change law _ _ _ _ = _
        rw [py B _ (validU a hk),Nat.zero_add,Nat.sub_add_cancel hi]⟩
  have hlt : LinearMap.ker β < LinearMap.ker (β (P B 0)) := by
    apply lt_of_le_not_ge
    · intro u hu
      rw [LinearMap.mem_ker]
      change law B (single k) (P B 0) u = _
      rw [comm, show law B (single k) u = 0 from hu, LinearMap.zero_apply]
    intro h
    have hm : P B (a-1) ∈ LinearMap.ker (β (P B 0)) := by
      change law B (single k) _ _ = _
      rw [pp, P_zero B (by omega)]
    have hz : β (P B (a-1)) (TwoStrings.Y B (single k) 0) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp (h hm)) _
    unfold β at hz
    rw [py B _ (validU a hk), show a-1+0+1 = a by omega,
      TwoStrings.Y, dif_pos (Nat.lt_succ_self a)] at hz
    exact B.ne_zero _ hz
  have h1 := Submodule.finrank_mono hr
  rw [cut_rank] at h1
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := (β (P B 0)).finrank_range_add_finrank_ker
  have he : finrank ℂ (Vec (radicalDim (H a))) = a+(a+1) := by
    rw [finrank_eq_card_basis B]
    simp [Idx]
  rw [he] at h3
  change finrank ℂ (LinearMap.ker β) < 2
  omega

theorem lower_extra (ha : 2 ≤ a) (hk : 2 ≤ k) :
    TwoStrings.Y C (lower k) (a-1) - tip k • P C (a-1) ∈ LinearMap.ker (law C (lower k)) := by
  have hh := validV a hk
  rw [LinearMap.mem_ker]
  apply C.ext
  rintro (i|i)
  · rw [← P_fin C, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      yp C _ hh, pp, Y_end C _ (by omega)]
    exact sub_self _
  rw [← Y_fin C (lower k), map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    yy C _ hh, py C _ hh, Y_end C _ (by omega), LinearMap.zero_apply]
  simp only [square, lower, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    value, one_smul]
  rcases hk.eq_or_lt with rfl | hk
  · simp [tip]
  · rw [P_zero C (by omega)]
    simp [tip,hk.ne']

theorem lower_ann (ha : 2 ≤ a) (hk : 2 ≤ k) : 2 ≤ annDim (law C (lower k)) := by
  let K := LinearMap.ker (law C (lower k))
  let S := ℂ ∙ P C (a-1)
  have hs : P C (a-1) ∈ S := Submodule.mem_span_singleton_self _
  have he : finrank ℂ S = 1 := by
    apply finrank_span_singleton
    rw [P, dif_pos (by omega : a-1 < a+1)]
    exact C.ne_zero _
  have ht : P C a ∈ K := by
    change law C (lower k) _ = _
    apply C.ext
    rintro (i|i)
    · rw [← P_fin C, pp, P_zero C (by omega), LinearMap.zero_apply]
    rw [← Y_fin C (lower k), py C _ (validV a hk), Y_zero C _ (validV a hk) (by omega),
      LinearMap.zero_apply]
  have hl : cut C (a-1) (a-1) ≤ K ⊔ S := by
    apply cut_le C (lower k)
    · intro i hi hu
      rcases (show i = a-1 ∨ i = a by omega) with rfl|rfl
      · exact Submodule.mem_sup_right hs
      · exact Submodule.mem_sup_left ht
    intro i hi hu
    rw [show i = a-1 by omega]
    exact Submodule.mem_sup.mpr ⟨_,lower_extra C ha hk,_,S.smul_mem (tip k) hs,sub_add_cancel _ _⟩
  have h1 := Submodule.finrank_mono hl
  rw [cut_rank] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq K S
  change 2 ≤ finrank ℂ K
  omega

theorem no_return (ha : 2 ≤ a) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ¬ Degenerates (law C (lower k)) (law B (single l)) :=
  fun hd ↦ (upper_ann B ha hl).not_ge ((lower_ann C ha hk).trans hd.annDim_le)

end FiniteHilbert.Binary.Middle
