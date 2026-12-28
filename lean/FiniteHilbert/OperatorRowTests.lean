import FiniteHilbert.JointAvoidance
import FiniteHilbert.MinorRowLinear

/-! Select rows which detect failure of finitely many linear conditions. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

theorem row_tests [Infinite K] (T : Op K n) (k : ℕ)
    (D : Finset (Submodule K K[X])) :
    ∃ v : Fin k → Fin n → K, ∀ M ∈ D, (∀ l, operatorMinor T v l ∈ M) →
      ∀ (u : Fin k → Fin n → K) l, operatorMinor T u l ∈ M := by
  classical
  let α := { M : Submodule K K[X] // M ∈ D ∧
    ∃ u : Fin k → Fin n → K, ∃ l, operatorMinor T u l ∉ M }
  letI : Finite α := Finite.of_injective (fun m : α ↦ (⟨m.1,m.2.1⟩ : ↥D))
    fun _ _ h ↦ Subtype.ext (congrArg (fun m : ↥D ↦ m.val) h)
  choose u l hl using fun a : α ↦ a.property.2
  obtain ⟨v,hv⟩ := joint (fun a w ↦ operatorMinor T w (l a)) (fun a : α ↦ a.val)
    (fun a w i ↦ Or.inl (linear_row T w (l a) i)) (fun a ↦ ⟨u a,hl a⟩)
  refine ⟨v,fun M hm h w d ↦ ?_⟩
  by_contra hwd
  exact hv ⟨M,hm,w,d,hwd⟩ (h _)

end FiniteHilbert.PencilIndex
