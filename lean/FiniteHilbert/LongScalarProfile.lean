import FiniteHilbert.SingleOutputFrame
import HilbertModality.Carry
import HilbertModality.Admissibility

/-!
# Binary profiles with a scalar tail of arbitrary length
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}

open Terminal

def hilbert (d e : ℕ) : HF := lower 2 d ++ block 1 (e+1-d)

theorem lastDegree_eq (he : d ≤ e) : lastDegree (hilbert d e) = e := by
  simp only [lastDegree,hilbert,block,List.length_append,lower_length,List.length_replicate]
  omega

theorem coeff_before {i : ℕ} (hi : i < d) : coeff (hilbert d e) i = monomialCount 2 i := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [hilbert]; omega)]
  simp only [hilbert,List.getElem_append_left (by simpa using hi : i < (lower 2 d).length)]
  simp [lower]

theorem coeff_after {i : ℕ} (hi : d ≤ i) (he : i ≤ e) : coeff (hilbert d e) i = 1 := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [hilbert,block]; omega)]
  simp only [hilbert,List.getElem_append_right (by simpa using hi : (lower 2 d).length ≤ i)]
  simp [block]

theorem embDim_eq (hd : 2 ≤ d) : embDim (hilbert d e) = 2 := by
  rw [embDim,coeff_before hd,Rows.binary_monomials]

theorem head_eq (hd : 2 ≤ d) : (hilbert d e).head? = some 1 := by
  have h := coeff_before (e := e) (show 0 < d by omega)
  rw [coeff,List.getD_eq_getElem _ _ (by simp [hilbert]; omega)] at h
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [hilbert]; omega),h]
  simp [monomialCount]

theorem wellFormed_eq (hd : 2 ≤ d) : wellFormed (hilbert d e) = true := by
  rw [wellFormed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨head_eq hd,fun x hx ↦ decide_eq_true ?_⟩
  have hm := List.mem_of_mem_tail hx
  rcases List.mem_append.mp hm with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [Rows.binary_monomials]
    exact Nat.succ_pos _
  exact (List.mem_replicate.mp h).2.symm ▸ Nat.zero_lt_one

theorem growth (hd : 2 ≤ d) (he : d ≤ e) : Admissible (hilbert d e) := by
  rw [Admissible,admissibleTest,wellFormed_eq hd,lastDegree_eq he,Bool.true_and,
    List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  apply decide_eq_true
  by_cases h : j+2 < d
  · rw [coeff_before h,coeff_before (show j+1 < d by omega),monomialCount,monomialCount,
      ← Nat.multichoose_eq,← Nat.multichoose_eq,Lex.raise_full]
  rw [coeff_after (by omega) (by omega)]
  apply le_trans _ (Lex.raise_ge j _)
  by_cases h' : j+1 < d
  · rw [coeff_before h',Rows.binary_monomials]
    omega
  rw [coeff_after (by omega) (by omega)]

theorem realizable (hd : 2 ≤ d) (he : d ≤ e) : Realizable (hilbert d e) :=
  (admissible_iff_realizable (wellFormed_eq hd)).mp (growth hd he)


theorem card_eq (hd : 2 ≤ d) (he : d ≤ e) :
    e + Fintype.card (Mixed d) = radicalDim (hilbert d e) := by
  have hl := drop_sum_eq (hilbert d e) 0
  have hs := drop_sum_eq (profile 2 d 1) 0
  rw [List.drop_zero,coeff_zero (wellFormed_eq hd)] at hl
  rw [List.drop_zero,coeff_zero (Terminal.well (by decide) hd (by decide))] at hs
  simp only [Nat.zero_add,List.drop_one] at hl hs
  change (hilbert d e).sum = 1 + radicalDim (hilbert d e) at hl
  change (profile 2 d 1).sum = 1 + radicalDim (profile 2 d 1) at hs
  rw [← last_card hd] at hs
  simp only [hilbert,block,profile,List.sum_append,List.sum_replicate,smul_eq_mul,mul_one,
    List.sum_singleton] at hl hs ⊢
  omega

def frame (hd : 2 ≤ d) (he : d ≤ e) : Frame e d (radicalDim (hilbert d e)) :=
  let hc : Fintype.card (Idx e d) = Fintype.card (Fin (radicalDim (hilbert d e))) := by
    simp only [Idx,Fintype.card_sum,Fintype.card_fin,card_eq hd he]
  (Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq hc).symm

end FiniteHilbert.LongScalar
