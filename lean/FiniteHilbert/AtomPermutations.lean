import FiniteHilbert.AtomSwaps
import FiniteHilbert.BinaryClassification

/-!
# Classification of the induced permutations of two-point classes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

private theorem two_positions {p : Equiv.Perm ℕ} (hab : a ≠ b)
    (ht : ∀ i, i = p i ∨ (i = a ∨ i = b) ∧ (p i = a ∨ p i = b)) :
    p = Equiv.refl ℕ ∨ p = Equiv.swap a b := by
  by_cases h₁ : p a = a
  · left
    ext i
    change p i = i
    rcases ht i with he|⟨rfl|rfl,hi⟩
    · exact he.symm
    · exact h₁
    exact hi.resolve_left fun h ↦ hab (p.injective (h₁.trans h.symm))
  right
  have h₂ : p a = b := ((ht a).resolve_left (Ne.symm h₁)).2.resolve_left h₁
  have h₃ : p b = a := by
    have hn : p b ≠ b := fun h ↦ hab (p.injective (h₂.trans h.symm))
    exact ((ht b).resolve_left (Ne.symm hn)).2.resolve_right hn
  ext i
  by_cases hi : i = a
  · rw [hi,h₂,Equiv.swap_apply_left]
  by_cases hj : i = b
  · rw [hj,h₃,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact ((ht i).resolve_right (fun h ↦ (h.1.elim hi hj))).symm

theorem only_permitted : permitted d (action h g q) := by
  have ht (i : ℕ) : tied d i (action h g q i) := by
    by_cases hi : Valid d i
    · exact tied_index h g q hi
    exact Or.inl (action_admissible h g q i hi).symm
  by_cases h₇ : d = 7
  · simp [tied,h₇] at ht
    exact (two_positions (a := 2) (b := 3) (by decide) ht).imp_right (fun h ↦ .inl ⟨h₇,h⟩)
  by_cases h₈ : d = 8
  · simp [tied,h₈] at ht
    exact (two_positions (a := 3) (b := 4) (by decide) ht).imp_right (fun h ↦ .inr ⟨h₈,h⟩)
  left
  ext i
  exact (show i = action h g q i by simpa [tied,h₇,h₈] using ht i).symm

theorem permutations (hd : 4 ≤ d) (p : Equiv.Perm ℕ) :
    (∃ q : S ≃o T, action h g q = p) ↔ Nonempty (k ≃ K) ∧ permitted d p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(h.classification g hd).mp ⟨q⟩,only_permitted h g q⟩
  rintro ⟨⟨e⟩,ht⟩
  exact exists_iso h g (by omega) ht e

theorem permutations_self (hd : 0 < d) (p : Equiv.Perm ℕ) :
    (∃ q : S ≃o S, action h h q = p) ↔ permitted d p := by
  refine ⟨?_,fun ht ↦ exists_iso h h hd ht (Equiv.refl k)⟩
  rintro ⟨q,rfl⟩
  exact only_permitted h h q

end FiniteHilbert.BinaryForms.Common
