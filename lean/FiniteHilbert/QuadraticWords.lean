import FiniteHilbert.QuadraticShapes
import FiniteHilbert.ShiftedExtension

/-!
# From shifted pairs to quadratic monomials

The two indices of a quadratic word are unordered. Restricting to
the upper triangle removes the ambiguity without choosing an order
on equal factors.
-/

namespace FiniteHilbert.Monomial.Quadratic
open Finset Enumerate

variable {n i j k l : ℕ} {S : Finset (Word n)}

def word (n : ℕ) (p : ℕ × ℕ) : Word n :=
  if h : p.1 ≤ p.2 ∧ p.2 < n then {⟨p.1,h.1.trans_lt h.2⟩} + {⟨p.2,h.2⟩}
  else 0

theorem word_eq (h : i ≤ j ∧ j < n) :
    word n (i,j) = {⟨i,h.1.trans_lt h.2⟩} + {⟨j,h.2⟩} := dif_pos h

theorem word_inj (h : i ≤ j ∧ j < n) (h' : k ≤ l ∧ l < n)
    (he : word n (i,j) = word n (k,l)) : (i,j) = (k,l) := by
  rw [word_eq h,word_eq h'] at he
  have hi : (⟨i,h.1.trans_lt h.2⟩ : Fin n) ∈
      ({⟨k,h'.1.trans_lt h'.2⟩} + {⟨l,h'.2⟩} : Word n) := by rw [← he]; simp
  have hk : (⟨k,h'.1.trans_lt h'.2⟩ : Fin n) ∈
      ({⟨i,h.1.trans_lt h.2⟩} + {⟨j,h.2⟩} : Word n) := by rw [he]; simp
  simp only [Multiset.mem_add,Multiset.mem_singleton,Fin.mk.injEq] at hi hk
  obtain rfl : i = k := by omega
  have := Multiset.singleton_inj.mp (add_left_cancel he)
  exact Prod.ext rfl (congrArg Fin.val this)

theorem sorted_pair {w : Word n} (h : w.card = 2) :
    ∃ i j : Fin n, i ≤ j ∧ w = {i}+{j} := by
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp h
  rcases le_total i j with hi | hj
  · exact ⟨i,j,hi,(Multiset.singleton_add _ _).symm⟩
  exact ⟨j,i,hj,(Multiset.pair_comm i j).trans (Multiset.singleton_add _ _).symm⟩

def words (A : Shapes n) := A.val.image (word n)

theorem card_words (A : Shapes n) : (words A).card = A.val.card := by
  apply card_image_of_injOn
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk
  exact word_inj (A.property.bounds hi) (A.property.bounds hk)

theorem words_degree (A : Shapes n) {w : Word n} (h : w ∈ words A) : w.card = 2 := by
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp h
  rw [word_eq (A.property.bounds hi),Multiset.card_add]
  rfl

theorem mem_words (A : Shapes n) (h : i ≤ j ∧ j < n) :
    word n (i,j) ∈ words A ↔ (i,j) ∈ A.val := by
  refine ⟨fun hw ↦ ?_,mem_image_of_mem _⟩
  obtain ⟨⟨k,l⟩,hk,he⟩ := mem_image.mp hw
  exact word_inj (A.property.bounds hk) h he ▸ hk

theorem pair_words (A : Shapes n) (a b : Fin n) :
    {a} + {b} ∈ words A ↔ (min a.val b.val,max a.val b.val) ∈ A.val := by
  rcases le_total a.val b.val with h|h
  · rw [min_eq_left h,max_eq_right h,← mem_words A ⟨h,b.isLt⟩,word_eq ⟨h,b.isLt⟩]
  rw [min_eq_right h,max_eq_left h,← mem_words A ⟨h,a.isLt⟩,word_eq ⟨h,a.isLt⟩,add_comm]

theorem words_shifted (A : Shapes n) : Shifted (words A) := by
  intro a b hab w hw
  have hd := words_degree A hw
  rw [Multiset.card_add,Multiset.card_singleton] at hd
  obtain ⟨c,rfl⟩ := Multiset.card_eq_one.mp (show w.card = 1 by omega)
  rw [pair_words] at hw ⊢
  exact A.property.up hw (by omega) (by omega) (by omega) (by omega)

theorem words_injective : Function.Injective (words (n := n)) := by
  have sub (A B : Shapes n) (h : words A = words B) : A.val ⊆ B.val := by
    rintro ⟨i,j⟩ hi
    have hb := A.property.bounds hi
    exact (mem_words B hb).mp (h ▸ (mem_words A hb).mpr hi)
  exact fun A B h ↦ Subtype.ext (Subset.antisymm (sub A B h) (sub B A h.symm))

theorem replace_both (hs : Shifted S) {a b c d : Fin n} (hac : a ≤ c) (hbd : b ≤ d)
    (h : {a}+{b} ∈ S) : {c}+{d} ∈ S := by
  have hc : {c}+{b} ∈ S := hac.eq_or_lt.elim (fun he ↦ he ▸ h) (fun hl ↦ hs hl _ h)
  rw [add_comm] at hc ⊢
  exact hbd.eq_or_lt.elim (fun he ↦ he ▸ hc) (fun hl ↦ hs hl _ hc)

theorem exists_shape (hd : ∀ w ∈ S, w.card = 2) (hs : Shifted S) :
    ∃ A : Shapes n, words A = S := by
  let T := (range n ×ˢ range n).filter fun p ↦ p.1 ≤ p.2 ∧ word n p ∈ S
  have ht {i j} : (i,j) ∈ T ↔ (i ≤ j ∧ j < n) ∧ word n (i,j) ∈ S := by
    simp only [T,mem_filter,mem_product,mem_range]
    exact ⟨fun h ↦ ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩,fun h ↦
      ⟨⟨h.1.1.trans_lt h.1.2,h.1.2⟩,h.1.1,h.2⟩⟩
  have hu : Upper n T := by
    refine ⟨fun h ↦ (ht.mp h).1,?_⟩
    intro i j k l h hik hjl hkl hl
    obtain ⟨h,h'⟩ := ht.mp h
    apply ht.mpr
    refine ⟨⟨hkl,hl⟩,?_⟩
    rw [word_eq h] at h'
    rw [word_eq ⟨hkl,hl⟩]
    exact replace_both hs (Fin.mk_le_mk.mpr hik) (Fin.mk_le_mk.mpr hjl) h'
  refine ⟨⟨T,hu⟩,?_⟩
  change T.image (word n) = S
  ext w
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,he⟩ := mem_image.mp h
    exact he ▸ (ht.mp hi).2
  intro h
  obtain ⟨i,j,hij,rfl⟩ := sorted_pair (hd w h)
  have h' : i.val ≤ j.val ∧ j.val < n := ⟨hij,j.isLt⟩
  exact mem_image.mpr ⟨(i.val,j.val),ht.mpr ⟨h',by rw [word_eq h']; exact h⟩,word_eq h'⟩

end FiniteHilbert.Monomial.Quadratic
