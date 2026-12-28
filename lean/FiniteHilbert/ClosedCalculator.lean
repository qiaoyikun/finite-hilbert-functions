import FiniteHilbert.QuadraticClosed
import FiniteHilbert.BinaryClosed
import FiniteHilbert.CalculatorCorrect

/-!
# Counts and representatives of closed classes

All variables are numbered from zero. A standard monomial is the
sorted list of its letters, with repetition. The unit is the empty list.
-/

open HilbertModality
namespace FiniteHilbert.Calculator
open Monomial Monomial.Enumerate

abbrev StandardWords := List (List ℕ)

def letters {n : ℕ} (w : Monomial.Word n) : List ℕ := (w.sort (· ≤ ·)).map Fin.val

def standardWords {n : ℕ} (D : Finset (Monomial.Word n)) : StandardWords :=
  (D.image letters).sort (· ≤ ·)

def closedList (H : HF) : List StandardWords :=
  ((diagrams H).image standardWords).sort (· ≤ ·)

private def generalCount (H : HF) : ℕ :=
  if admissibleTest H then
    if embDim H ≤ 2 then 1
    else if (row? H).isSome then 1
    else (diagrams H).card
  else 0

/-- Evaluate the quadratic formula before doing a general growth test.
For remaining inputs we shortcut finite rows and binary functions. -/
def closedCount (H : HF) : ℕ :=
  match H with
  | [1,n,r] => if wellFormed H then Monomial.Quadratic.fast n r else 0
  | _ => generalCount H

theorem letters_injective {n : ℕ} : Function.Injective (letters (n := n)) := by
  intro w v h
  have he : w.sort (· ≤ ·) = v.sort (· ≤ ·) := List.map_injective_iff.mpr Fin.val_injective h
  rw [← Multiset.sort_eq (· ≤ ·) w,he,Multiset.sort_eq]

theorem standardWords_injective {n : ℕ} :
    Function.Injective (standardWords (n := n)) := by
  intro D E h
  apply Finset.image_injective letters_injective
  ext w
  rw [← Finset.mem_sort (· ≤ ·),← Finset.mem_sort (s := E.image letters) (· ≤ ·)]
  exact iff_of_eq (congrArg (fun s ↦ w ∈ s) h)

theorem words_nodup {n : ℕ} (D : Finset (Monomial.Word n)) :
    (standardWords D).Nodup := Finset.sort_nodup _ _

theorem mem_standardWords {n : ℕ} (D : Finset (Monomial.Word n)) (w : Monomial.Word n) :
    letters w ∈ standardWords D ↔ w ∈ D := by
  rw [standardWords,Finset.mem_sort,Finset.mem_image]
  exact ⟨fun ⟨_,h,he⟩ ↦ letters_injective he ▸ h,fun h ↦ ⟨_,h,rfl⟩⟩

private theorem generalCount_correct (H : HF) : generalCount H = Nat.card (Monomial.Closed H) := by
  unfold generalCount
  split
  · rename_i ha
    split
    · exact (binary_closed (H := H) ha (by assumption)).symm
    split
    · rename_i h
      obtain ⟨r,_⟩ := Option.isSome_iff_exists.mp h
      exact r.closed.symm
    exact diagrams_card H
  rename_i h
  rw [← diagrams_card,diagrams,if_neg h,Finset.card_empty]

theorem closedCount_correct (H : HF) : closedCount H = Nat.card (Monomial.Closed H) := by
  unfold closedCount
  split
  · rename_i n r
    split
    · rw [Monomial.Quadratic.fast_correct]
      exact Monomial.Quadratic.count_closed (by assumption)
    rename_i h
    have hn : ¬ Admissible [1,n,r] := fun ha ↦ h ha.wellFormed
    unfold Admissible at hn
    rw [← generalCount_correct,generalCount,if_neg hn]
  exact generalCount_correct _

theorem closedList_correct (H : HF) :
    (closedList H).Nodup ∧ (closedList H).length = closedCount H ∧
      ∃ f : Monomial.Closed H → StandardWords, Function.Injective f ∧
        (∀ s, s ∈ closedList H ↔ ∃ a, f a = s) ∧
        ∀ a, ∃ D : Finset (Monomial.Word (embDim H)), f a = standardWords D ∧
          Monomial.Diagram H D ∧ Shifted D ∧
          Nonempty ((Poly (embDim H) ⧸ Monomial.ideal D) ≃ₐ[ℂ] a.val.out.val.carrier) := by
  refine ⟨Finset.sort_nodup _ _,?_,fun a ↦ standardWords ((classify H).symm a).val,
    fun _ _ he ↦ (classify H).symm.injective (Subtype.ext (standardWords_injective he)),?_,?_⟩
  · rw [closedList,Finset.length_sort,Finset.card_image_of_injective _ standardWords_injective,
      diagrams_card,closedCount_correct]
  · intro s
    rw [closedList,Finset.mem_sort,Finset.mem_image]
    constructor
    · rintro ⟨D,hD,rfl⟩
      exact ⟨classify H ⟨D,hD⟩,by simp only [Equiv.symm_apply_apply]⟩
    exact fun ⟨a,h⟩ ↦ ⟨_,((classify H).symm a).property,h⟩
  intro a
  let D := (classify H).symm a
  have hd := (mem_diagrams.mp D.property).2
  exact ⟨D.val,rfl,hd.1,hd.2,by
    have he := classify_quotient D
    dsimp only [D] at he
    rwa [Equiv.apply_symm_apply] at he⟩

end FiniteHilbert.Calculator
