import FiniteHilbert.WordDimension
import FiniteHilbert.Full

/-!
# Missing monomials and full layers

If every surviving word survives all single-letter substitutions, every
nonempty layer is full. Conversely a full truncation has no forbidden
substitution, even by a higher-degree monomial.
-/

open HilbertModality
namespace FiniteHilbert.Monomial
open Enumerate Flags

variable {H : HF} {n : ℕ} {D : Finset (Word n)}

theorem Diagram.full_layer (h : Diagram H D) (k : ℕ) :
    coeff H k = monomialCount n k ↔ ∀ w : Word n, w.card = k → w ∈ D := by
  let f : ↥(layer D k) → Sym (Fin n) k :=
    fun w ↦ ⟨w.val,(mem_layer.mp w.property).2⟩
  have hi : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun u : Sym (Fin n) k ↦ (u : Word n)) h)
  have hc : Fintype.card ↥(layer D k) = coeff H k :=
    (Fintype.card_coe _).trans (h.counts k)
  have hd : Fintype.card (Sym (Fin n) k) = monomialCount n k := by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,monomialCount]
  have hb := Fintype.bijective_iff_injective_and_card f
  rw [and_iff_right hi,hc,hd] at hb
  rw [← hb]
  constructor
  · intro hb w hw
    obtain ⟨v,hv⟩ := hb.surjective ⟨w,hw⟩
    have he : v.val = w := congrArg (fun u : Sym (Fin n) k ↦ (u : Word n)) hv
    exact he ▸ (mem_layer.mp v.property).1
  intro hh
  exact ⟨hi,fun w ↦ ⟨⟨w.val,mem_layer.mpr ⟨hh _ w.property,w.property⟩⟩,rfl⟩⟩

theorem same_degree (h : ∀ (i j : Fin n) t, {i}+t ∈ D → {j}+t ∈ D)
    (u v : Word n) (he : u.card = v.card) : Raises D u v := by
  induction u using Multiset.induction_on generalizing v with
  | empty =>
    obtain rfl : v = 0 := Multiset.card_eq_zero.mp he.symm
    exact ⟨rfl,fun _ ↦ id⟩
  | cons i u ih =>
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp
      (by rw [← he,Multiset.card_cons]; omega))
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [Multiset.card_cons,Multiset.card_cons] at he
    rw [← Multiset.singleton_add,← Multiset.singleton_add]
    exact Raises.add ⟨by simp,h i j⟩ (ih v (Nat.succ.inj he))

theorem coeff_positive (hw : wellFormed H = true) {i : ℕ} (hi : i < lastDegree H) :
    0 < coeff H (i+1) := by
  simp only [wellFormed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
  have ht : i < H.tail.length := by simpa [lastDegree] using hi
  have he : i+1 < H.length := by unfold lastDegree at hi; omega
  rw [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he]
  exact hw.2 _ (by simpa only [List.getElem_tail] using List.getElem_mem ht)

variable {S : Finset (Word (embDim H))}

theorem Diagram.full_of_all_moves (h : Diagram H S) (hw : wellFormed H = true)
    (hm : ∀ (i j : Fin (embDim H)) t, {i}+t ∈ S → {j}+t ∈ S) :
    H = [1] ∨ f1 H = true := by
  have hh : H.head? == some 1 := (Bool.and_eq_true _ _).mp hw |>.1
  by_cases he : lastDegree H = 0
  · left
    match H with
    | [] => contradiction
    | [_] => simpa using hh
    | _::_::_ => simp [lastDegree] at he
  right
  have hp : 1 ≤ embDim H := coeff_positive hw (Nat.pos_of_ne_zero he)
  simp only [f1,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq]
  refine ⟨⟨⟨hp,Nat.pos_of_ne_zero he⟩,by simpa using hh⟩,?_⟩
  intro i hi
  apply (h.full_layer _).mpr
  intro w hw'
  have hc := coeff_positive hw hi
  rw [← h.counts] at hc
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hc
  have hv := Finset.mem_filter.mp hu
  simpa only [add_zero] using (same_degree hm u w (hv.2.trans hw'.symm)).2 0
    (by simpa using hv.1)

theorem Diagram.mem_full (h : Diagram H S) (hf : H = [1] ∨ f1 H = true)
    {w : Word (embDim H)} (hw : w.card ≤ lastDegree H) : w ∈ S := by
  by_cases hz : w.card = 0
  · rw [Multiset.card_eq_zero.mp hz]
    exact h.unit
  rcases hf with rfl | hf
  · exact (hz (Nat.eq_zero_of_le_zero hw)).elim
  simp only [f1,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at hf
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  exact (h.full_layer _).mp (hf.2 i (by omega)) w hi

theorem Diagram.no_obstructions (h : Diagram H S) (hf : H = [1] ∨ f1 H = true) :
    obstructions S = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨i,u⟩ hu
  obtain ⟨hm,t,_,hn,ht⟩ := Finset.mem_filter.mp hu
  have hp : 0 < u.card := Multiset.card_pos.mpr (Finset.mem_erase.mp (Finset.mem_product.mp hm).2).1
  apply hn
  apply h.mem_full hf
  have hh : (u+t).card ≤ lastDegree H := h.bound ht
  rw [Multiset.card_add] at hh
  rw [Multiset.card_add,Multiset.card_singleton]
  omega

theorem Diagram.singles (h : Diagram H S) (i : Fin (embDim H)) : ({i} : Word _) ∈ S :=
  (h.full_layer 1).mp (by simp [monomialCount,embDim]) _ (Multiset.card_singleton i)

end FiniteHilbert.Monomial
