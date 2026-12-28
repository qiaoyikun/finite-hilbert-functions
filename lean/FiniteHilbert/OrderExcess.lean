import FiniteHilbert.OrderRecovery
import HilbertModality.CountAtMostOne

/-!
# Exactly counting ambiguity

Give one representative to every order, and one further representative
to each ambiguous order. The remaining functions are the nontrivial
Pascal pairs and the two excesses at lengths seven and nine.
-/

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Inverse

def correction (l : ℕ) : ℕ := if l = 7 then 1 else if l = 9 then 2 else 0

private theorem mult_singleton (l : ℕ) (h : (1,0) ∈ keys l) :
    mult l (1,0) = 1 + (if 1 < mult l (1,0) then 1 else 0) + ordered l := by
  rw [mem_keys] at h
  change 0 < (fibre l 1 0).card at h
  unfold mult
  simp only [singleton_count] at h ⊢
  by_cases hl : 3 ≤ l
  · have ht : trivialCount l = 2 := by
      unfold trivialCount bit
      rw [if_pos (by omega),if_pos (by omega)]
    rw [if_neg (by omega),ht]
    split <;> omega
  rw [small_ordered (by omega)] at h ⊢
  interval_cases l
  · exact False.elim ((by decide : ¬0 < smallOrdered 0 + trivialCount 0) h)
  · decide
  · decide

theorem mult_decomposition {l : ℕ} {p : ℕ × ℕ} (h : p ∈ keys l) :
    mult l p = 1 + (if 1 < mult l p then 1 else 0) +
      (if p = (1,0) then ordered l else 0) + (if p = (3,2) then correction l else 0) := by
  obtain ⟨v,e⟩ := p
  by_cases hv : v = 1
  · subst v
    obtain rfl := no_covers h
    simpa using mult_singleton l h
  have hm := (mem_keys _ _).mp h
  have ho : (v,e) ≠ (1,0) := by simp [hv]
  rw [if_neg ho,add_zero]
  rcases sharp (l := l) (e := e) hv with ⟨he,hn⟩ | ⟨he,hn⟩ | hu
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp [mult,hn,correction]
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp [mult,hn,correction]
  change mult l (v,e) ≤ 2 at hu
  have hn : (if (v,e) = (3,2) then correction l else 0) = 0 := by
    split
    · rename_i hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      unfold correction
      split
      · subst l
        exact False.elim ((by decide : ¬3 ≤ 2) (three_at_seven ▸ hu))
      split
      · subst l
        exact False.elim ((by decide : ¬4 ≤ 2) (four_at_nine ▸ hu))
      rfl
    rfl
  rw [hn]
  split <;> omega

private theorem pascal_term (l : ℕ) :
    (if (1,0) ∈ keys l then ordered l else 0) = ordered l := by
  by_cases h : 1 ≤ l
  · have h₁ : (1,0) ∈ keys l := by
      rw [mem_keys]
      exact (fibre_pos l 1 0).mpr ⟨.chain 1,.inl ⟨rfl,h⟩,rfl⟩
    exact if_pos h₁
  have hl : l = 0 := by omega
  subst l
  rw [small_ordered (by decide)]
  split <;> rfl

private theorem correction_term (l : ℕ) :
    (if (3,2) ∈ keys l then correction l else 0) = correction l := by
  by_cases h : 5 ≤ l
  · have h₃ : (3,2) ∈ keys l := by
      rw [mem_keys]
      exact (fibre_pos l 3 2).mpr ⟨.chain 3,.inr ⟨by decide,h⟩,rfl⟩
    exact if_pos h₃
  simp [correction, show l ≠ 7 by omega,show l ≠ 9 by omega]

theorem count_decomposition (l : ℕ) :
    Length.num l = OrderShape.count l + (ambiguous l).card + ordered l + correction l := by
  rw [← sum_mult]
  calc
    _ = ∑ p ∈ keys l, (1 + (if 1 < mult l p then 1 else 0) +
        (if p = (1,0) then ordered l else 0) +
        (if p = (3,2) then correction l else 0)) :=
      Finset.sum_congr rfl (fun _ h ↦ mult_decomposition h)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_ite_eq',Finset.sum_ite_eq',pascal_term,correction_term,ambiguous,
        Finset.card_filter, Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
      rw [show (keys l).card = OrderShape.count l from OrderShape.count_pairs l]

end FiniteHilbert.Inverse
