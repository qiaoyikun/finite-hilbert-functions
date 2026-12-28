import FiniteHilbert.FreeCoordinates
import FiniteHilbert.GridAvoidance

/-!
# Simultaneous rational points on an invariant affine graph

The open conditions may have arbitrary complex coefficients.
-/

noncomputable section
open Cardinal MvPolynomial HilbertModality
namespace FiniteHilbert.Coordinates

variable {ι κ : Type} {S : Set (ι → ℂ)} {d : ℕ} (g : Graph S d)

include g in
theorem Graph.simultaneous (k : Subfield ℂ) (hκ : #κ < #k)
    (hs : ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ S, σ ∘ z ∈ S)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ i, ∃ z ∈ S, eval z (p i) ≠ 0) :
    ∃ z ∈ S, Set.range z ⊆ k ∧ ∀ i, eval z (p i) ≠ 0 := by
  choose q hq using fun i ↦ PolyOn.eval g.poly (p i)
  have hn (i) : ∃ y, eval y (q i) ≠ 0 := by
    obtain ⟨z,hz,hz'⟩ := hp i
    refine ⟨z ∘ g.j,(hq i _).symm.trans_ne ?_⟩
    exact (congrArg (fun v ↦ eval v (p i)) (g.recover hz)).trans_ne hz'
  obtain ⟨y,hy⟩ := grid (⟨Subtype.val,Subtype.val_injective⟩ : k ↪ ℂ) q hκ hn
  exact ⟨_,g.mem _,g.over k hs y,fun i ↦ (hq i _).trans_ne (hy i)⟩

end FiniteHilbert.Coordinates
