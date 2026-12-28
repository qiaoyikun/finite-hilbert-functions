import FiniteHilbert.SharpWeight

/-! Exact Hilbert coefficients for the two kinds of extremal shifted layers. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp

/-- Number of words with at most c letters outside the final segment. -/
def Side.size (s : Side) (n j c : ℕ) : ℕ :=
  match s with
  | .first => if c < j then monomialCount n j - monomialCount n (j-(c+1))
              else monomialCount n j
  | .last => monomialCount n c

noncomputable section
variable {n j c : ℕ} (hn : 2 ≤ n) {w : Word n}

def allWords (n j : ℕ) : Finset (Word n) :=
  Finset.univ.image (fun u : Sym (Fin n) j ↦ (u : Word n))

theorem mem_allWords : w ∈ allWords n j ↔ w.card = j := by
  rw [allWords,Finset.mem_image]
  exact ⟨by rintro ⟨u,_,rfl⟩; exact u.property,
    fun h ↦ ⟨⟨w,h⟩,Finset.mem_univ _,rfl⟩⟩

theorem card_allWords (n j : ℕ) : (allWords n j).card = monomialCount n j := by
  rw [allWords,Finset.card_image_of_injective _ Sym.coe_injective,Finset.card_univ,
    Sym.card_sym_eq_choose,Fintype.card_fin,monomialCount]

/-- Words divisible by the given power of one variable. -/
def multiples (i : Fin n) (j c : ℕ) : Finset (Word n) :=
  (allWords n (j-c)).image fun w ↦ Multiset.replicate c i + w

theorem mem_multiples (i : Fin n) (h : c ≤ j) :
    w ∈ multiples i j c ↔ w.card = j ∧ c ≤ w.count i := by
  rw [multiples,Finset.mem_image,Multiset.le_count_iff_replicate_le,
    Multiset.le_iff_exists_add]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨by rw [Multiset.card_add,Multiset.card_replicate,mem_allWords.mp hv]; omega, v,rfl⟩
  rintro ⟨hw,v,rfl⟩
  rw [Multiset.card_add,Multiset.card_replicate] at hw
  exact ⟨v,mem_allWords.mpr (by omega),rfl⟩

theorem card_multiples (i : Fin n) (j c : ℕ) :
    (multiples i j c).card = monomialCount n (j-c) := by
  rw [multiples,Finset.card_image_of_injective,card_allWords]
  exact fun _ _ h ↦ add_left_cancel h

namespace Side
variable (s : Side)

def band (s : Side) (hn : 2 ≤ n) (j c : ℕ) :=
  (allWords n j).filter fun w ↦ s.cost hn w ≤ c

theorem mem_band : w ∈ s.band hn j c ↔ w.card = j ∧ s.cost hn w ≤ c := by
  rw [band,Finset.mem_filter,mem_allWords]

theorem band_card (hc : c ≤ j) : (s.band hn j c).card = s.size n j c := by
  cases s with
  | first =>
    rw [size]
    split
    · rename_i h
      have hs : multiples (lo hn) j (c+1) ⊆ allWords n j :=
        fun _ hw ↦ mem_allWords.mpr ((mem_multiples _ h).mp hw).1
      have he : first.band hn j c = allWords n j \ multiples (lo hn) j (c+1) := by
        ext u
        rw [Finset.mem_sdiff,mem_band,mem_allWords,mem_multiples _ h,cost]
        omega
      rw [he]
      have ht := Finset.card_sdiff_add_card_eq_card hs
      rw [card_allWords,card_multiples] at ht
      exact Nat.eq_sub_of_add_eq ht
    rename_i h
    have he : first.band hn j c = allWords n j := by
      ext u
      rw [mem_band,mem_allWords]
      exact and_iff_left_of_imp fun hu ↦ (first.cost_bound hn u).trans (by omega)
    rw [he,card_allWords]
  | last =>
    have he : last.band hn j c = multiples (hi hn) j (j-c) := by
      ext u
      rw [mem_band,mem_multiples _ (Nat.sub_le _ _),cost]
      omega
    rw [he,card_multiples,show j-(j-c) = c by omega,size]

include hn in
theorem size_strict {a b : ℕ} (hab : a < b) (hb : b ≤ j) :
    s.size n j a < s.size n j b := by
  obtain ⟨v,hv,hc⟩ := s.exists_word hn hb
  rw [← s.band_card hn (hab.le.trans hb),← s.band_card hn hb]
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun u hu ↦ ?_)).mpr
  · exact ⟨v,(s.mem_band hn).mpr ⟨hv,hc.le⟩,fun h ↦
      hab.not_ge (hc ▸ ((s.mem_band hn).mp h).2)⟩
  obtain ⟨h₁,h₂⟩ := (s.mem_band hn).mp hu
  exact (s.mem_band hn).mpr ⟨h₁,h₂.trans hab.le⟩

include hn in
theorem size_inj {a b : ℕ} (ha : a ≤ j) (hb : b ≤ j) (he : s.size n j a = s.size n j b) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((s.size_strict hn h hb).ne he).elim
  · exact h
  exact ((s.size_strict hn h ha).ne he.symm).elim

end Side
end
end FiniteHilbert.Monomial.Sharp
