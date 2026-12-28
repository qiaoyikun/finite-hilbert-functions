import FiniteHilbert.DeterminantFiberTable

/-! Every coordinate in the indicated table is indispensable. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}
variable {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}

def Separates (D : Projection n 2) (mode : ℂ → Bool) (C : Finset (Σ _ : ℂ, ℕ)) : Prop :=
  ∀ U V : Fiber D, (∀ X ∈ C, value U mode X = value V mode X) →
    U.algebraClass = V.algebraClass

theorem essential (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    {C : Finset (Σ _ : ℂ, ℕ)} (hc : C ⊆ queries D S) :
    Separates D mode C ↔ C = queries D S := by
  constructor
  · intro he
    apply Finset.Subset.antisymm hc
    intro X hx
    by_contra h
    obtain ⟨U,V,hu,hv⟩ := omit_query hn g hd mode hx
    exact hu (he U V fun Y hy ↦ hv Y (hc hy) (fun e ↦ h (e ▸ hy)))
  rintro rfl
  exact fun U V ↦ class_of_table U V mode hs

theorem sharp_entry (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    (hx : X ∈ queries D S) :
    ∃ U V : Fiber D, U.algebraClass ≠ V.algebraClass ∧
      ∀ Y ∈ queries D S, (value U mode Y = value V mode Y ↔ Y ≠ X) := by
  obtain ⟨U,V,hu,hv⟩ := omit_query hn g hd mode hx
  refine ⟨U,V,hu,fun Y hy ↦ ⟨fun he heq ↦ hu (class_of_table U V mode hs ?_),hv Y hy⟩⟩
  intro Z hz
  by_cases hc : Z = X
  · rwa [hc,← heq]
  exact hv Z hz hc

end FiniteHilbert.Segre.LocalTest
