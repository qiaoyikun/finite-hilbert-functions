import FiniteHilbert.TwoStrings
import HilbertModality.Stretched

/-! The powers and Hilbert functions of two-string tables. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.TwoStrings

variable {e b d : ℕ} (B : Frame e b d) (L : Rule)

def deg : Idx e b → ℕ := Sum.elim Fin.val Fin.val

theorem P_mem {t i : ℕ} (h : t ≤ i) : P B i ∈ Words.layer B deg t := by
  by_cases hi : i < e
  · rw [P, dif_pos hi]
    exact Words.word_mem _ _ _ h
  rw [P_zero B (le_of_not_gt hi)]
  exact Submodule.zero_mem _

theorem Y_mem {t i : ℕ} (h : t ≤ i) : Y B L i ∈ Words.layer B deg t := by
  by_cases hi : i < b
  · rw [Y, dif_pos hi]
    exact Words.word_mem _ _ _ h
  rw [Y_end B L (le_of_not_gt hi)]
  exact Submodule.smul_mem _ _ (P_mem B h)

theorem square_mem (h : Valid e b L) {t i : ℕ} (hi : t ≤ i+1) :
    square B L i ∈ Words.layer B deg t := by
  apply list_sum_mem
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  have ha := h.square z hz
  cases z with
  | pure n a => exact Submodule.smul_mem _ _ (P_mem B (hi.trans (Nat.add_le_add_left ha.1 i)))
  | mixed n a => exact Submodule.smul_mem _ _ (Y_mem B L (hi.trans (Nat.add_le_add_left ha i)))

theorem reach (h : Valid e b L) (t i : ℕ) (hi : t ≤ i) :
    P B i ∈ powerFromOne (law B L) t ∧ Y B L i ∈ powerFromOne (law B L) t := by
  induction t generalizing i with
  | zero => exact ⟨Submodule.mem_top, Submodule.mem_top⟩
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨hp, hy⟩ := ih i (by omega)
      simpa only [pp, py B L h, Nat.zero_add] using
        And.intro (law_mul_mem (P B 0) hp) (law_mul_mem (P B 0) hy)

theorem powers (h : Valid e b L) (t : ℕ) :
    powerFromOne (law B L) t = Words.layer B deg t := by
  apply Words.powers
  · rintro (i|i) (j|j) <;> rw [on_basis] <;> simp only [products, deg, Sum.elim_inl,
      Sum.elim_inr]
    · exact P_mem B (by omega)
    · exact Y_mem B L (by omega)
    · exact Y_mem B L (by omega)
    · exact square_mem B L h (by omega)
  rintro (i|i) u hu
  · rw [← P_fin]
    exact (reach B L h u _ hu).1
  · rw [← Y_fin B L]
    exact (reach B L h u _ hu).2

def tailEquiv (e b t : ℕ) : {i : Idx e b // t ≤ deg i} ≃ Idx (e-t) (b-t) where
  toFun
    | ⟨.inl i, h⟩ => .inl ⟨i.val-t, by change t ≤ i.val at h; omega⟩
    | ⟨.inr i, h⟩ => .inr ⟨i.val-t, by change t ≤ i.val at h; omega⟩
  invFun
    | .inl i => ⟨.inl ⟨i.val+t, by omega⟩, Nat.le_add_left _ _⟩
    | .inr i => ⟨.inr ⟨i.val+t, by omega⟩, Nat.le_add_left _ _⟩
  left_inv := by
    rintro ⟨i|i,h⟩ <;> change t ≤ i.val at h
    · exact Subtype.ext (congrArg Sum.inl (Fin.ext (Nat.sub_add_cancel h)))
    · exact Subtype.ext (congrArg Sum.inr (Fin.ext (Nat.sub_add_cancel h)))
  right_inv := by
    rintro (i|i) <;> exact congrArg _ (Fin.ext (Nat.add_sub_cancel _ _))

theorem power_rank (h : Valid e b L) (t : ℕ) :
    finrank ℂ (powerFromOne (law B L) t) = (e-t)+(b-t) := by
  rw [powers B L h, Words.layer_rank, Nat.card_congr (tailEquiv _ _ _), Nat.card_sum,
    Nat.card_fin, Nat.card_fin]

def hilbert (a s : ℕ) : HF := 1 :: (block 2 a ++ block 1 s)

theorem radical_dim (a s : ℕ) : radicalDim (hilbert a s) = a+s+a := by
  simp [hilbert, radicalDim, block, List.sum_replicate]
  omega

theorem degree (a s : ℕ) : lastDegree (hilbert a s) = a+s := by
  simp [hilbert, lastDegree, block]

theorem tail_sum (a s t : ℕ) :
    ((hilbert a s).drop (t+1)).sum = (a+s-t)+(a-t) := by
  change ((block 2 a ++ block 1 s).drop t).sum = _
  simp only [block, List.drop_append_eq_append_drop, List.drop_replicate, List.length_replicate,
    List.sum_append, List.sum_replicate, smul_eq_mul]
  omega

theorem frame (e b : ℕ) {a s : ℕ} (h : e+b = a+s+a) :
    Nonempty (Frame e b (radicalDim (hilbert a s))) := by
  have he : Fintype.card (Idx e b) = Fintype.card (Fin (radicalDim (hilbert a s))) := by
    simp [Idx, radical_dim, h]
  exact ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq he).symm⟩

theorem mem {a s : ℕ} (B : Frame e b (radicalDim (hilbert a s)))
    (h : Valid e b L) (ht : e = a+s ∧ b = a ∨ b = a+s ∧ e = a) :
    law B L ∈ X (hilbert a s) := by
  refine ⟨?_, comm B L, assoc B L h, ?_, ?_⟩
  · simp [wellFormed, hilbert, block, List.all_eq_true]
  · rw [← Submodule.finrank_eq_zero, power_rank B L h, degree]
    omega
  intro t _
  rw [power_rank B L h, tail_sum]
  omega

end FiniteHilbert.TwoStrings
