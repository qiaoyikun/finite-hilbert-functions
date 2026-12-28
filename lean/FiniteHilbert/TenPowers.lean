import FiniteHilbert.TenAssoc
import HilbertModality.Stretched

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} (B : Frame k m) (D : Data)
local notation "μ" => law B D

def wt : Key k → ℕ
  | .inl (.inl i) | .inl (.inr i) => i.val
  | .inr _ => 0

/-- The indexing of Cut starts from one. -/
def Cut (i : ℕ) := Words.layer B wt (i-1)

theorem P_mem (hi : 0 < i) (h : j ≤ i) : P B i ∈ Cut B j := by
  by_cases h' : i ≤ k
  · rw [P,dif_pos ⟨hi,h'⟩]
    exact Words.word_mem _ _ _ (by simp only [wt];omega)
  rw [P_zero B (by omega)]
  exact Submodule.zero_mem _

theorem Y_mem (hi : 0 < i) (h : j ≤ i) : Y B i ∈ Cut B j := by
  by_cases h' : i ≤ k
  · rw [Y,dif_pos ⟨hi,h'⟩]
    exact Words.word_mem _ _ _ (by simp only [wt];omega)
  rw [Y_zero B (by omega)]
  exact Submodule.zero_mem _

theorem V_mem (hi : 0 < i) (h : j ≤ i) (p : Pair) : V B i p ∈ Cut B j :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (P_mem B hi h)) (Submodule.smul_mem _ _ (Y_mem B hi h))

theorem cut_le {W : Submodule ℂ (Vec m)}
    (hP : ∀ i, 0 < i → j ≤ i → i ≤ k → P B i ∈ W)
    (hY : ∀ i, 0 < i → j ≤ i → i ≤ k → Y B i ∈ W)
    (hZ : j ≤ 1 → Z B ∈ W) : Cut B j ≤ W := by
  rw [Cut,Words.layer,Submodule.span_le]
  rintro _ ⟨(i|i)|⟨⟩,hi,rfl⟩
  · change j-1 ≤ i.val at hi
    rw [← P_fin B i]
    exact hP _ (by omega) (by omega) i.isLt
  · change j-1 ≤ i.val at hi
    rw [← Y_fin B i]
    exact hY _ (by omega) (by omega) i.isLt
  change j-1 ≤ 0 at hi
  exact hZ (by omega)

theorem cut_anti (h : i ≤ j) : Cut B j ≤ Cut B i := by
  apply Submodule.span_mono
  apply Set.image_mono
  exact fun _ ht ↦ (Nat.sub_le_sub_right h 1).trans ht

theorem cut_one : Cut B 1 = ⊤ := by
  simp [Cut,Words.layer,B.span_eq]

theorem cut_end (hi : k < i) (hk : 3 ≤ k) : Cut B i = ⊥ := by
  apply le_bot_iff.mp
  apply cut_le <;> intros <;> omega

theorem reach (h : i < j) :
    P B j ∈ powerFromOne μ i ∧ Y B j ∈ powerFromOne μ i := by
  induction i generalizing j with
  | zero => exact ⟨Submodule.mem_top,Submodule.mem_top⟩
  | succ i ih =>
    obtain ⟨hx,hy⟩ := ih (by omega : i < j-1)
    have hp := law_mul_mem (P B 1) hx
    have hq := law_mul_mem (P B 1) hy
    rw [pp B D (by omega) (by omega),show 1+(j-1)=j by omega] at hp
    rw [py B D (by omega) (by omega),show 1+(j-1)=j by omega] at hq
    exact ⟨hp,hq⟩

theorem entry_mem (hk : 3 ≤ k) (hp : 2 ≤ D.p) (a b : Key k) :
    entry B D a b ∈ Cut B (wt b+2) := by
  rcases a with (i|i)|⟨⟩ <;> rcases b with (j|j)|⟨⟩ <;> simp only [entry,wt]
  · exact P_mem _ (by omega) (by omega)
  · exact Y_mem _ (by omega) (by omega)
  · exact Submodule.zero_mem _
  · exact Y_mem _ (by omega) (by omega)
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (P_mem _ (by omega) (by omega)))
      (Submodule.smul_mem _ _ (P_mem _ (by omega) (by omega)))
  · split
    · exact V_mem _ (by omega) (by omega) _
    exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · split
    · exact V_mem _ (by omega) (by omega) _
    exact Submodule.zero_mem _
  exact V_mem _ (by omega) (by omega) _

theorem powers (hk : 3 ≤ k) (hp : 2 ≤ D.p) (t : ℕ) :
    powerFromOne μ t = Cut B (t+1) := by
  apply Words.powers
  · intro a b
    rw [on_basis]
    exact entry_mem B D hk hp _ _
  rintro ((i|i)|⟨⟩) t ht
  · rw [← P_fin B i]
    exact (reach B D (Nat.lt_succ_of_le ht)).1
  · rw [← Y_fin B i]
    exact (reach B D (Nat.lt_succ_of_le ht)).2
  change t ≤ 0 at ht
  rw [show t = 0 by omega]
  exact Submodule.mem_top

def layerIndex (k t : ℕ) :
    {i : Key k // t+1 ≤ wt i} ≃ (Fin (k-(t+1)) ⊕ Fin (k-(t+1))) where
  toFun
    | ⟨.inl (.inl i),hi⟩ => .inl ⟨i.val-(t+1),by change t+1 ≤ i.val at hi;omega⟩
    | ⟨.inl (.inr i),hi⟩ => .inr ⟨i.val-(t+1),by change t+1 ≤ i.val at hi;omega⟩
    | ⟨.inr _,hi⟩ => False.elim (by change t+1 ≤ 0 at hi;omega)
  invFun
    | .inl i => ⟨.inl (.inl ⟨i.val+(t+1),by omega⟩),by simp only [wt];omega⟩
    | .inr i => ⟨.inl (.inr ⟨i.val+(t+1),by omega⟩),by simp only [wt];omega⟩
  left_inv := by
    rintro ⟨(i|i)|u,h⟩ <;> simp [wt] at h
    all_goals apply Subtype.ext;dsimp only;congr 3;simp [Nat.sub_add_cancel h]
  right_inv := by rintro (i|i) <;> simp

theorem rank (k t : ℕ) {m : ℕ} (B : Frame k m) :
    finrank ℂ (Cut B (t+2)) = 2*(k-(t+1)) := by
  rw [Cut,show t+2-1 = t+1 by omega,Words.layer_rank, Nat.card_congr (layerIndex k t),
    Nat.card_sum,Nat.card_fin,two_mul]

theorem mem (B : FrameAt n) (hp : 2 ≤ D.p) : law B D ∈ HilbertModality.X (F n) := by
  have he : lastDegree (F n) = n+3 := by simp [F,Ternary.Ten.F,block,lastDegree]
  refine ⟨?_,comm B D,assoc B D (by omega) hp,?_,?_⟩
  · simp [wellFormed,F,Ternary.Ten.F,block]
  · rw [he,powers B D (by omega) hp,cut_end B (by omega) (by omega)]
  intro t _
  rw [powers B D (by omega) hp]
  cases t with
  | zero =>
    rw [cut_one,finrank_top,finrank_eq_card_basis B]
    simp [Key,F,Ternary.Ten.F,block,List.sum_replicate]
    omega
  | succ t =>
    rw [rank]
    change _ = (List.drop (t+2) ([1,3] ++ List.replicate (n+2) 2)).sum
    rw [show t+2 = ([1,3] : HF).length+t by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
    omega

end FiniteHilbert.Ten
