import FiniteHilbert.TopLevel
import FiniteHilbert.OpenClasses

/-!
# Dense families and greatest vertices in an irreducible locus
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF}

theorem dense_in_iff {S T : Set (Classes H)} (hs : S ⊆ T) (ht : IsIrreducible T) :
    T ⊆ closure S ↔ familyDimension S = familyDimension T := by
  constructor
  · intro hc
    have he := Set.Subset.antisymm (closure_mono hs) (closure_minimal hc isClosed_closure)
    rw [← familyDimension_closure S,he,familyDimension_closure]
  intro he
  have hp := (Moduli.irreducible_iff_prime _).mp ht
  have hin : laws T ⊆ lawClosure (laws S) := by
    by_contra hn
    have hl := lawDim_lt_of_prime hp ((Moduli.laws_mono hs).trans (subset_lawClosure _)) hn
    rw [family_shift,family_shift,he] at hl
    exact lt_irrefl _ hl
  intro a ha
  obtain ⟨b,rfl⟩ := LawSpace.surjective H a
  exact (Moduli.mem_closure _ b).mpr (hin ((mem_laws _ b.locus).mpr ha))

variable (hi : IsIrreducible (Set.univ : Set (Classes H))) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)

include hi hd

theorem greatest_iff (a : Classes H) : IsTop a ↔ fiberDimension a = d := by
  have h := dense_in_iff (Set.subset_univ {a}) hi
  rw [Moduli.closure_singleton,family_singleton,hd,natDim_injective.eq_iff] at h
  exact (show IsTop a ↔ Set.univ ⊆ Set.Iic a from
    ⟨fun ht y _ ↦ ht y,fun hs y ↦ hs (Set.mem_univ y)⟩).trans h

theorem greatest_exists_iff : (∃ a : Classes H, IsTop a) ↔ maxFiber H = d := by
  have hn : Nonempty (Classes H) := ⟨hi.1.choose⟩
  constructor
  · rintro ⟨a,ha⟩
    exact le_antisymm (maxFiber_bound hn hd)
      (((greatest_iff hi hd a).mp ha).symm.trans_le (le_maxFiber a))
  intro he
  obtain ⟨a,ha⟩ := topLevel_nonempty hn
  exact ⟨a,(greatest_iff hi hd a).mpr ((show fiberDimension a = _ from ha).trans he)⟩

end FiniteHilbert.Presentation
