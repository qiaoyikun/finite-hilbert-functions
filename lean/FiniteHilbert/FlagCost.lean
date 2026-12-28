import FiniteHilbert.PlaneTransport

/-!
# Relative parameter count for a Grassmannian

Once U and X are preserved, at most (w-u)(x-w) further scalars
force preservation of W. This includes both endpoints of the interval.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable [Fintype ι]

theorem flag_cost (h : U ≤ W) (hx : W ≤ X) :
    ∃ Z : Set ℂ, Z.Finite ∧
      Z.ncard ≤ (finrank ℂ W - finrank ℂ U) * (finrank ℂ X - finrank ℂ W) ∧
      ∀ σ : ℂ ≃+* ℂ, C.preserves σ U → C.preserves σ X →
        (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  obtain ⟨b,j,hb,hj⟩ := normalized_basis C.read C.injective W
  obtain ⟨u,hu⟩ := quotient_generators h b
  obtain ⟨t,ht⟩ := supplement (X := X) C.read C.injective j (by
    intro y
    obtain ⟨x,he,hv⟩ := hj y
    exact ⟨x,hx he,hv⟩)
  let v := fun i ↦ (b (u i)).val
  let z := fun p : Fin (finrank ℂ W - finrank ℂ U) × Fin (finrank ℂ X - finrank ℂ W) ↦
    C.read (v p.1) (t p.2)
  refine ⟨Set.range z,Set.finite_range z,?_,?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
    simp only [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,le_refl]
  intro σ hU hX hz
  apply C.of_generators σ hU v (fun i ↦ (b (u i)).property) hu h
  intro i
  have hv : v i ∈ X := hx (b (u i)).property
  apply ht _ (hX _ hv) _ hv
  · intro l
    simp only [C.coord,v,hb]
    split <;> simp
  intro l
  rw [C.coord]
  exact hz _ (Set.mem_range_self (f := z) (i,l))

end FiniteHilbert.Coordinates.Transport
