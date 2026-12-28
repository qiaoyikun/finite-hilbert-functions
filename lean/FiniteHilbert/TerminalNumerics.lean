import FiniteHilbert.TerminalTrunc

/-!
# Recovering a full-growth profile from the ranks of powers
-/

open HilbertModality HilbertModality.PlaneCubic
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

include h

theorem letters_pos : 0 < embDim H := by
  have hw := h.well
  have hd := h.degree
  match H with
  | [] | [_] => simp [lastDegree] at hd
  | _ :: m :: H =>
    simp [wellFormed] at hw
    exact hw.2.1

theorem positive_last : 0 < lastSize H := by
  have hw := h.well
  have hd := h.degree
  rw [wellFormed,Bool.and_eq_true,List.all_eq_true] at hw
  have hl : lastDegree H < H.length := by unfold lastDegree at *; omega
  rw [lastSize,List.drop_eq_getElem_cons hl,List.sum_cons]
  have hm : H[lastDegree H] ∈ H.tail := by
    rw [← List.drop_one]
    exact List.mem_of_mem_drop (i := lastDegree H - 1) (by
      rw [List.drop_drop,show 1+(lastDegree H-1) = lastDegree H by omega,
        List.drop_eq_getElem_cons hl]
      exact List.mem_cons_self)
  have ht := of_decide_eq_true (hw.2 _ hm)
  omega

theorem slots : lastSize H + r = monomialCount (embDim H) (lastDegree H) := by
  have hn := h.letters_pos
  have hd := h.degree
  let n := embDim H
  let d := lastDegree H
  have ht := same_ranks (H := H) (K := profile n d (monomialCount n d))
    (emb _ _ hd).symm (Terminal.degree n d _).symm d
  rw [h.ranks d (by omega) le_rfl, rank_full (full hn hd) d,tail_sum _ _ le_rfl,
    List.drop_eq_nil_of_le (by simp : (lower n d).length ≤ d),List.sum_nil,zero_add] at ht
  exact ht

theorem profile_eq : H = profile (embDim H) (lastDegree H) (lastSize H) := by
  let K := profile (embDim H) (lastDegree H) (lastSize H)
  have hk : Shape K r := shape h.letters_pos h.degree h.positive_last h.slots
  have hn : embDim H = embDim K := (emb _ _ h.degree).symm
  have hd : lastDegree H = lastDegree K := (Terminal.degree _ _ _).symm
  have hl : H.length = K.length := by
    have hh := h.degree
    unfold lastDegree at hd hh
    omega
  have same (i : ℕ) (hi : 1 ≤ i) : (H.drop i).sum = (K.drop i).sum := by
    by_cases ht : i ≤ lastDegree H
    · have hr := same_ranks hn hd i
      rw [h.ranks _ hi ht,hk.ranks _ hi (ht.trans_eq hd)] at hr
      exact Nat.add_right_cancel hr
    have he : H.length ≤ i := by unfold lastDegree at ht; omega
    rw [List.drop_eq_nil_of_le he,List.drop_eq_nil_of_le (hl.ge.trans he)]
  change H = K
  apply List.ext_getElem hl
  intro i hi hj
  cases i with
  | zero =>
    have hh : H.head? = K.head? :=
      (show H.head? = some 1 by
        simpa [wellFormed] using (Bool.and_eq_true _ _).mp h.well |>.1).trans
        (head _ _ h.degree).symm
    simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using hh
  | succ i =>
    have hu := same (i+1) (by omega)
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,List.sum_cons,List.sum_cons,
      same _ (by omega)] at hu
    exact Nat.add_right_cancel hu

omit h in
theorem characterize (H : HF) (r : ℕ) :
    Shape H r ↔ ∃ n d q, 0 < n ∧ 2 ≤ d ∧ 0 < q ∧ q + r = monomialCount n d ∧
      H = profile n d q := by
  refine ⟨fun a ↦ ⟨_,_,_,a.letters_pos,a.degree,a.positive_last,a.slots,a.profile_eq⟩,?_⟩
  rintro ⟨n,d,q,hn,hd,hq,hs,rfl⟩
  exact shape hn hd hq hs

end FiniteHilbert.Terminal.Shape
