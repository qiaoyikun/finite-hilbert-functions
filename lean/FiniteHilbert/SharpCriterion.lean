import FiniteHilbert.SharpProfile

/-! Necessity and sufficiency of the strict decrease after a partial layer. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial.Sharp.Side
open Enumerate

variable (s : Side) {H : HF} (hn : 2 ≤ embDim H) {D : Finset (Word (embDim H))}

theorem standard_two (hf : s.Fits H) (i j k : Fin (embDim H)) (v : Word (embDim H))
    (hw : {j}+({k}+v) ∈ s.standard hn) : {i}+v ∈ s.standard hn := by
  simp only [mem_standard,Multiset.card_add,Multiset.card_singleton,cost_add] at hw ⊢
  refine ⟨by omega,?_⟩
  have hc := s.letter_bound hn i
  have hv := s.cost_bound hn v
  by_cases h : s.threshold H (1+v.card) < 1+v.card
  · have ht := hf.2 (1+v.card) (by omega) h
    rw [add_comm (1+v.card) 1] at ht
    omega
  omega

theorem standard_subset (hf : s.Fits H) :
    obstructions (s.standard hn) ⊆ rectangle (s.allowed hn) := by
  rintro ⟨i,u⟩ h
  obtain ⟨hm,t,_,hi,ht⟩ := Finset.mem_filter.mp h
  have hu : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hm).2).1
  obtain ⟨j,v,rfl⟩ := split_nonempty (Multiset.card_pos.mpr hu)
  by_cases hv : v = 0
  · subst v
    rw [add_zero] at ht ⊢
    have hcost : s.cost hn {j} < s.cost hn {i} := by
      by_contra! hbad
      apply hi
      simp only [mem_standard,cost_add,Multiset.card_add,Multiset.card_singleton] at ht ⊢
      exact ⟨ht.1,(Nat.add_le_add_right hbad _).trans ht.2⟩
    rw [letter,letter] at hcost
    rw [rectangle_single]
    by_cases hj : j ∈ s.allowed hn
    · refine ⟨fun hi' ↦ ?_,hj⟩
      rw [if_pos hi'] at hcost
      omega
    rw [if_neg hj] at hcost
    split at hcost <;> omega
  obtain ⟨k,w,rfl⟩ := split_nonempty (Multiset.card_pos.mpr hv)
  have hd : w + ({j} + ({k} + t)) ∈ s.standard hn := by
    change ({j}+({k}+w)) + t ∈ s.standard hn at ht
    rw [show w + ({j} + ({k} + t)) = ({j}+({k}+w)) + t by
      rw [add_left_comm w,add_left_comm w,add_assoc,add_assoc]]
    exact ht
  exact (hi (s.standard_two hn hf i j k t ((s.standard_diagram hn hf).down _ _ hd))).elim

theorem standard_rectangle (hw : wellFormed H = true)
    (hfull : ¬(H = [1] ∨ f1 H = true)) (hf : s.Fits H) :
    obstructions (s.standard hn) = rectangle (s.allowed hn) := by
  apply Finset.eq_of_subset_of_card_le (s.standard_subset hn hf)
  rw [s.rectangle_card]
  exact ((s.standard_diagram hn hf).obstruction_bound hw hfull).2

variable (h : Diagram H D) (hr : obstructions D ⊆ rectangle (s.allowed hn))

include h hr in
theorem layer_of_rectangle (hw : wellFormed H = true) (j : ℕ) (hj : j ≤ lastDegree H) :
    layer D j = s.band hn j (s.threshold H j) ∧
    s.size (embDim H) j (s.threshold H j) = coeff H j := by
  have hne : (layer D j).Nonempty := by
    apply Finset.card_pos.mp
    rw [show (layer D j).card = coeff H j from h.counts j]
    cases j with
    | zero => rw [coeff_zero hw]; decide
    | succ j => exact coeff_positive hw hj
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image _ (s.cost hn) hne
  obtain ⟨hu',hj'⟩ := mem_layer.mp hu
  have hc : s.cost hn u ≤ j := (s.cost_bound hn u).trans_eq hj'
  have he : layer D j = s.band hn j (s.cost hn u) := by
    ext w
    rw [mem_band]
    exact ⟨fun h' ↦ ⟨(mem_layer.mp h').2,hmax w h'⟩,fun h' ↦ mem_layer.mpr
      ⟨s.initial hn hr h.down hu' (hj'.trans h'.1.symm) h'.2,h'.1⟩⟩
  have hsize : s.size (embDim H) j (s.cost hn u) = coeff H j := by
    rw [← s.band_card hn hc,← he]
    exact h.counts j
  rw [s.threshold_eq hn hc hsize]
  exact ⟨he,hsize⟩

include h hr in
theorem eq_standard (hw : wellFormed H = true) : D = s.standard hn := by
  ext w
  rw [mem_standard]
  have hj (hw' : w.card ≤ lastDegree H) : w ∈ D ↔ s.cost hn w ≤ s.threshold H w.card := by
    have e := (s.layer_of_rectangle hn h hr hw w.card hw').1
    have he := Finset.ext_iff.mp e w
    simpa only [mem_layer,mem_band,and_true,true_and] using he
  exact ⟨fun hd ↦ ⟨h.bound hd,(hj (h.bound hd)).mp hd⟩,fun ht ↦ (hj ht.1).mpr ht.2⟩

include h hr in
theorem fits_of_rectangle (hw : wellFormed H = true) : s.Fits H := by
  refine ⟨fun j hj ↦ (s.layer_of_rectangle hn h hr hw _ hj).2,?_⟩
  intro j hj hc
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := s.exists_word hn (show s.threshold H j ≤ j-1 by omega)
  have heq : 1+t.card = j := by omega
  have hm : ({hi hn}+{hi hn}) + t ∈ D := by
    rw [s.eq_standard hn h hr hw,mem_standard,add_assoc,Multiset.card_add,Multiset.card_add,
      Multiset.card_singleton,heq,add_comm 1 j,cost_add,cost_add,cost_hi,ht',zero_add,zero_add]
    exact ⟨hj,he⟩
  have hl := s.no_higher hn hr h.down (by simp) hm (lo hn)
  rw [s.eq_standard hn h hr hw,mem_standard,cost_add,cost_lo,ht',Multiset.card_add,
    Multiset.card_singleton,heq] at hl
  omega

theorem rectangle_iff (hd : Diagram H D) (hw : wellFormed H = true)
    (hfull : ¬(H = [1] ∨ f1 H = true)) :
    obstructions D = rectangle (s.allowed hn) ↔ s.Fits H ∧ D = s.standard hn := by
  constructor
  · intro he
    have hs : obstructions D ⊆ rectangle (s.allowed hn) := by rw [he]
    exact ⟨s.fits_of_rectangle hn hd hs hw,s.eq_standard hn hd hs hw⟩
  rintro ⟨hf,rfl⟩
  exact s.standard_rectangle hn hw hfull hf

end FiniteHilbert.Monomial.Sharp.Side
