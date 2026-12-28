import FiniteHilbert.BinaryIsomorphism
import FiniteHilbert.TerminalSlice

/-!
# A specialization of algebras induces a limit of ordered roots
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem limit_coefficients (hle : algebra h v ≤ algebra h u) :
    Limit (elementary '' images u) (elementary v) := by
  intro p hp
  have ev : elementary v = fun i ↦ readRoots L i (affine L v) :=
    funext fun i ↦ (read_affine v i).symm
  rw [ev]
  apply h.line_test (affine_monic v) hle (readRoots L) p
  intro z hz he
  obtain ⟨w,rfl⟩ := factor z hz
  obtain ⟨σ,hσ⟩ := (algebra_eq h (u := u) (v := w)).mp he.symm
  apply hp
  refine ⟨w ∘ σ,hσ,?_⟩
  ext i
  rw [← read_affine (L := L),affine_perm]

theorem limit_roots (hle : algebra h v ≤ algebra h u) :
    ∃ σ : Equiv.Perm (Fin (deg L)), Limit (images u) (v ∘ σ) :=
  order_lift (limit_coefficients h hle)

theorem necessary (hle : algebra h v ≤ algebra h u) :
    algebra h u = algebra h v ∨ Constant v ∨
      ∃ σ : Equiv.Perm (Fin (deg L)), SplitAt u (v ∘ σ) := by
  obtain ⟨σ,hσ⟩ := limit_roots h hle
  rcases ordered_limit hσ with he|hc|hp
  · exact .inl ((algebra_eq h).mpr ⟨σ,he⟩)
  · right
    left
    intro i j
    simpa using hc (σ.symm i) (σ.symm j)
  exact .inr (.inr ⟨σ,hp⟩)

end FiniteHilbert.BinaryForms
