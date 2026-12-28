import FiniteHilbert.MonomialShear
import FiniteHilbert.ShearIncrease

/-!
# Enumerating shifted subsets of a given size

Grow by one word at a time. All strict raises of a new word must
already be present. Conversely, removing a least-weight word from
a nonempty shifted set leaves another shifted set.
-/

open HilbertModality
namespace FiniteHilbert.Monomial.Enumerate

variable {n : ℕ} {S U : Finset (Word n)} {w : Word n} {k : ℕ}

def ready (S : Finset (Word n)) (w : Word n) : Bool :=
  decide (∀ i ∈ w, ∀ j : Fin n, i < j → {j} + w.erase i ∈ S)

theorem ready_iff :
    ready S w = true ↔ ∀ i j : Fin n, i < j → ∀ v, w = {i}+v → {j}+v ∈ S := by
  rw [ready,decide_eq_true_eq]
  constructor
  · intro h i j hij v he
    subst w
    simpa only [Multiset.singleton_add,Multiset.erase_cons_head] using
      h i (by simp) j hij
  intro h i hi j hij
  exact h i j hij _ (by rw [Multiset.singleton_add,Multiset.cons_erase hi])

theorem shifted_iff : Shifted S ↔ ∀ w ∈ S, ready S w = true := by
  refine ⟨fun h w hw ↦ ready_iff.mpr fun i j hij v he ↦ h hij _ (he ▸ hw),
    fun h i j hij v hv ↦ ready_iff.mp (h _ hv) i j hij v rfl⟩

def grow (U : Finset (Word n)) : ℕ → Finset (Finset (Word n))
  | 0 => {∅}
  | k+1 => (grow U k).biUnion fun S ↦
      ((U \ S).filter (fun w ↦ ready S w = true)).image fun w ↦ insert w S

theorem insert_shifted (hs : Shifted S) (h : ready S w = true) : Shifted (insert w S) := by
  intro i j hij v hv
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_insert.mp hv with he|he
  · exact ready_iff.mp h i j hij _ he.symm
  exact hs hij _ he

theorem peel (hs : Shifted S) (hn : S.Nonempty) :
    ∃ w ∈ S, Shifted (S.erase w) ∧ ready (S.erase w) w = true := by
  obtain ⟨w,hw,hle⟩ := Finset.exists_min_image S (weight 0) hn
  have ha (i j : Fin n) (hij : i < j) (v : Word n) (h : {i}+v ∈ S) :
      {j}+v ∈ S.erase w := by
    refine Finset.mem_erase.mpr ⟨?_,hs hij v h⟩
    intro he
    have he' := hle _ h
    rw [← he,weight_add,weight_add] at he'
    exact (letter_strict 0 hij).not_ge (Nat.le_of_add_le_add_right he')
  exact ⟨w,hw,fun i j hij v h ↦ ha _ _ hij v (Finset.mem_of_mem_erase h),
    ready_iff.mpr (fun i j hij v he ↦ ha i j hij v (he ▸ hw))⟩

theorem mem_grow : S ∈ grow U k ↔ S ⊆ U ∧ S.card = k ∧ Shifted S := by
  induction k generalizing S with
  | zero =>
    rw [grow,Finset.mem_singleton]
    refine ⟨?_,fun h ↦ Finset.card_eq_zero.mp h.2.1⟩
    rintro rfl
    exact ⟨Finset.empty_subset _,rfl,fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    rw [grow,Finset.mem_biUnion]
    constructor
    · rintro ⟨T,ht,h⟩
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hw
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hs,hk,hh⟩ := ih.mp ht
      exact ⟨Finset.insert_subset hu hs,by rw [Finset.card_insert_of_notMem hn,hk],
        insert_shifted hh hr⟩
    rintro ⟨h,hk,hs⟩
    obtain ⟨w,hw,he,hr⟩ := peel hs (Finset.card_pos.mp (by omega))
    refine ⟨_,ih.mpr ⟨(Finset.erase_subset _ _).trans h,by
      rw [Finset.card_erase_of_mem hw,hk,Nat.add_sub_cancel],he⟩,?_⟩
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨h hw,Finset.notMem_erase _ _⟩,hr⟩,Finset.insert_erase hw⟩

/-- Full layers and impossible sizes can be handled without recursion. -/
def choices (U : Finset (Word n)) (k : ℕ) : Finset (Finset (Word n)) :=
  if U.card < k then ∅
  else if U.card = k then
    if ∀ w ∈ U, ready U w = true then {U} else ∅
  else grow U k

theorem mem_choices : S ∈ choices U k ↔ S ⊆ U ∧ S.card = k ∧ Shifted S := by
  unfold choices
  split
  · rename_i h
    exact iff_of_false (Finset.notMem_empty _) fun hh ↦
      h.not_ge (hh.2.1 ▸ Finset.card_le_card hh.1)
  split
  · rename_i he
    split
    · rename_i hs
      rw [Finset.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨Finset.Subset.refl _,he,shifted_iff.mpr hs⟩,
        fun h ↦ Finset.eq_of_subset_of_card_le h.1 (he.trans h.2.1.symm).le⟩
    rename_i hs
    refine iff_of_false (Finset.notMem_empty _) fun h ↦ hs ?_
    have hh := Finset.eq_of_subset_of_card_le h.1 (he.trans h.2.1.symm).le
    exact shifted_iff.mp (hh ▸ h.2.2)
  exact mem_grow

theorem choices_bound (U : Finset (Word n)) (k : ℕ) :
    (choices U k).card ≤ U.card.choose k := by
  rw [← Finset.card_powersetCard]
  exact Finset.card_le_card fun _ hs ↦ Finset.mem_powersetCard.mpr
    ⟨(mem_choices.mp hs).1,(mem_choices.mp hs).2.1⟩

end FiniteHilbert.Monomial.Enumerate
