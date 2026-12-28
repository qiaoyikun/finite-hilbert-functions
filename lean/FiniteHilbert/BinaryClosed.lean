import FiniteHilbert.ShiftedClassification
import FiniteHilbert.Saturated

/-!
# The unique closed class in at most two generators

At fixed degree in a binary alphabet, shifted subsets are final
segments of a total order. Finiteness of the whole diagram is unnecessary.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial
open Flags

variable {n : ℕ} {H : HF} {D E : Finset (Word n)}

theorem raise_all (h : Shifted D) (u v : Word n) (he : u.card = v.card)
    (hle : ∀ i ∈ u, ∀ j ∈ v, i ≤ j) : Raises D u v := by
  induction u using Multiset.induction_on generalizing v with
  | empty =>
    have hv : v = 0 := Multiset.card_eq_zero.mp he.symm
    subst v
    exact ⟨rfl,fun _ ↦ id⟩
  | cons i u ih =>
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp
      (by rw [← he,Multiset.card_cons]; omega))
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [Multiset.card_cons,Multiset.card_cons] at he
    rw [← Multiset.singleton_add,← Multiset.singleton_add]
    exact (raise_letter h (hle _ (Multiset.mem_cons_self _ _) _ hj)).add
      (ih v (Nat.succ.inj he) (fun a ha b hb ↦ hle a (Multiset.mem_cons_of_mem ha)
        b (Multiset.mem_cons_of_mem hb)))

theorem binary_comparable (hn : n ≤ 2) (hD : Shifted D) (hE : Shifted E)
    (u v : Word n) (he : u.card = v.card) : Raises D u v ∨ Raises E v u := by
  induction k : u.card using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    by_cases hc : ∃ i ∈ u, i ∈ v
    · obtain ⟨i,hi,hj⟩ := hc
      obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hi
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hj
      rw [Multiset.card_cons,Multiset.card_cons] at he
      rw [Multiset.card_cons] at k
      rw [← Multiset.singleton_add,← Multiset.singleton_add]
      rcases ih u.card (by omega) u v (Nat.succ.inj he) rfl with h|h
      · exact Or.inl ((raise_letter hD le_rfl).add h)
      exact Or.inr ((raise_letter hE le_rfl).add h)
    by_cases hl : ∀ i ∈ u, ∀ j ∈ v, i ≤ j
    · exact Or.inl (raise_all hD _ _ he hl)
    push_neg at hl
    obtain ⟨i,hi,j,hj,hji⟩ := hl
    refine Or.inr (raise_all hE _ _ he.symm ?_)
    intro a ha b hb
    have h₁ : a ≠ i := fun h ↦ hc ⟨i,hi,h ▸ ha⟩
    have h₂ : b ≠ j := fun h ↦ hc ⟨j,h ▸ hb,hj⟩
    omega

theorem binary_subsingleton (hn : embDim H ≤ 2) : Subsingleton (ShiftedDiagrams H) := by
  have sub (D E : ShiftedDiagrams H) : D.val ⊆ E.val := by
    intro w hw
    by_contra hn'
    let A := D.val.filter (fun z ↦ z.card = w.card)
    let B := E.val.filter (fun z ↦ z.card = w.card)
    have he : A.card = B.card :=
      (D.property.1.counts _).trans (E.property.1.counts _).symm
    have hs : B ⊆ A := by
      intro v hv
      obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
      rcases binary_comparable hn D.property.2 E.property.2 w v he.symm with h|h
      · exact Finset.mem_filter.mpr ⟨by simpa using h.2 0 (by simpa using hw),he⟩
      exact (hn' (by simpa using h.2 0 (by simpa using hv))).elim
    have hm : w ∈ A := Finset.mem_filter.mpr ⟨hw,rfl⟩
    rw [← Finset.eq_of_subset_of_card_le hs he.le] at hm
    exact hn' (Finset.mem_filter.mp hm).1
  exact ⟨fun D E ↦ Subtype.ext (Finset.Subset.antisymm (sub D E) (sub E D))⟩

theorem binary_closed (ha : Admissible H) (hn : embDim H ≤ 2) :
    Nat.card (Closed H) = 1 := by
  letI := binary_subsingleton hn
  obtain ⟨a⟩ := (classes_nonempty_iff H).mpr ha
  obtain ⟨b,hb,_⟩ := closed_below a
  letI : Nonempty (ShiftedDiagrams H) := ⟨closedDiagram H ⟨b,hb⟩⟩
  rw [exact_closed ha.wellFormed]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- The unique closed orbit is a common target of finite saturated paths. -/
theorem binary_minimum (ha : Admissible H) (hn : embDim H ≤ 2) :
    ∃ b : Classes H, ClosedOrbit b ∧ ∀ a : Classes H, Relation.ReflTransGen Arrow a b := by
  obtain ⟨a⟩ := (classes_nonempty_iff H).mpr ha
  obtain ⟨b,hb,_⟩ := closed_below a
  refine ⟨b,hb,fun x ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := closed_below x
  have he : (⟨y,hy⟩ : Closed H) = ⟨b,hb⟩ := closedDiagram_injective H
    ((binary_subsingleton hn).elim _ _)
  rwa [show b = y from (congrArg Subtype.val he).symm]

end FiniteHilbert.Monomial
