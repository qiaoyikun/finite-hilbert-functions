import FiniteHilbert.ScalarLevels

/-!
# Disjoint coordinates for all vertices of a long scalar diagram
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}


abbrev Address (k : Subfield ℂ) :=
  Bool ⊕ {i : ℕ // Valid n i} ⊕ (Σ J, ↥(cell he k J))

def point : Address he k → vertices k n e
  | .inl false => bottom he k
  | .inl true => constantVertex he k
  | .inr (.inl i) => power he k i.val
  | .inr (.inr ⟨_,x⟩) => x.val

theorem point_bijective (k : Subfield ℂ) : Function.Bijective (point he (k := k)) := by
  have hp (i : {i : ℕ // Valid n i}) := height_power he k i.property
  have hx (I : Finset ℕ) (x : ↥(cell he k I)) := height_cell he x.property
  constructor
  · rintro (b|i|⟨I,x⟩) (c|j|⟨J,y⟩) h
    all_goals have heq := congrArg height h
    all_goals try cases b
    all_goals try cases c
    all_goals simp only [point,height_bottom,height_first,hp,hx] at heq
    all_goals try contradiction
    all_goals try rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext ((power_eq he k i.property j.property).mp h))
    change x.val = y.val at h
    have hj : I = J := cell_eq he x.property (h.symm ▸ y.property)
    subst J
    rw [show x = y from Subtype.ext h]
  intro x
  rcases levels he x with rfl|rfl|⟨i,hi,rfl⟩|⟨J,hJ⟩
  · exact ⟨.inl false,rfl⟩
  · exact ⟨.inl true,rfl⟩
  · exact ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
  exact ⟨.inr (.inr ⟨J,x,hJ⟩),rfl⟩

def coordinates (k : Subfield ℂ) : Address he k ≃ vertices k n e :=
  Equiv.ofBijective _ (point_bijective he k)

end FiniteHilbert.LongScalar.Exact
