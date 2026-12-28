import FiniteHilbert.ClosedQuadraticRanks

/-! Closed lower bounds on the nullity of a linear family of tests. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

theorem closed_nullity {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : Classes [1,n,q] → ℕ) (F : Projection n q →ₗ[ℂ] U →ₗ[ℂ] V)
    (he : ∀ (x : Classes [1,n,q]) (P : Projection n q), law P ∈ orbit x →
      d x = finrank ℂ (LinearMap.ker (F P))) (b : ℕ) :
    IsClosed {x | b ≤ d x} := by
  by_cases hb : b ≤ finrank ℂ U
  · apply closed_tests _ (fun _ : Unit ↦ F) (fun _ ↦ finrank ℂ U - b)
    intro x P hp
    change b ≤ d x ↔ ∀ _ : Unit, finrank ℂ (LinearMap.range (F P)) ≤ finrank ℂ U - b
    rw [he x P hp]
    have := (F P).finrank_range_add_finrank_ker
    exact ⟨fun _ _ ↦ by omega,fun h ↦ by have := h (); omega⟩
  have heq : {x | b ≤ d x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨P,hp⟩ := projection_in_orbit x
    change b ≤ d x at hx
    rw [he x P hp] at hx
    exact hb (hx.trans (Submodule.finrank_le _))
  rw [heq]
  exact isClosed_empty

end FiniteHilbert.Segre.Kronecker
