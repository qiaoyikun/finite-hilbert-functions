import FiniteHilbert.OmittedLocalQuery

/-! Congruence on the determinant fiber only uses its prescribed table. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}
variable {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}

theorem Fiber.queries_eq (U : Fiber D) (S : Finset ℂ) :
    queries U.pencil S = queries D S := by
  ext ⟨t,i⟩
  simp only [query_mem,U.orders]

theorem agree_iff (U V : Fiber D) (mode : ℂ → Bool)
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0) :
    (∀ X ∈ queries D S, value U mode X = value V mode X) ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n,
        ∀ x y, tensor U.pencil x y = tensor V.pencil (f x) (f y) := by
  have hm t := (hs t).trans (U.roots t).symm
  rw [← table_congruence U.regular V.regular mode hm,SameTable,U.queries_eq]
  exact ⟨fun he ↦ ⟨fun t _ ↦ (U.orders t).trans (V.orders t).symm,he⟩,And.right⟩

theorem class_of_table (U V : Fiber D) (mode : ℂ → Bool)
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    (he : ∀ X ∈ queries D S, value U mode X = value V mode X) :
    U.algebraClass = V.algebraClass := by
  obtain ⟨f,hf⟩ := (agree_iff U V mode hs).mp he
  apply (class_tensor U.realized V.realized).mpr
  exact ⟨LinearEquiv.refl ℂ _,f,f,hf⟩

end FiniteHilbert.Segre.LocalTest
