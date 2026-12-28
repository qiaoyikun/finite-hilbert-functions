import FiniteHilbert.InvariantPlaneCost

/-!
# Coordinates on a subspace stable under coefficient automorphisms

Any automorphism preserving the plane fixes its normalized basis.
A vector known to lie in that plane therefore needs at most its
dimension in extra coordinates.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable [Fintype ι]

theorem fixed_basis (W : Submodule ℂ V) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W,
      ∀ σ, C.preserves σ W → ∀ i, C.act σ (b i).val = (b i).val := by
  obtain ⟨j,e,he⟩ := projections (C.read.comp W.subtype)
    (C.injective.comp W.subtype_injective)
  let b := (Pi.basisFun ℂ (Fin (finrank ℂ W))).map e.symm
  refine ⟨b,fun σ hσ i ↦ ?_⟩
  have hb (l : Fin (finrank ℂ W)) :
      C.read (b i).val (j l) = if l=i then 1 else 0 := by
    change C.read.comp W.subtype (b i) _ = _
    rw [← he,Basis.map_apply,e.apply_symm_apply,Pi.basisFun_apply,Pi.single_apply]
  suffices he' : e ⟨C.act σ (b i).val,hσ _ (b i).property⟩ = e (b i) from
    congrArg Subtype.val (e.injective he')
  funext l
  rw [he,he]
  change C.read (C.act σ (b i).val) (j l) = C.read (b i).val (j l)
  rw [C.coord,hb]
  split <;> simp

theorem fixed_vectors {m : ℕ} (v : Fin m → V) (h : ∀ i, v i ∈ W) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ m * finrank ℂ W ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) → ∀ i, C.act σ (v i) = v i := by
  obtain ⟨j,e,he⟩ := projections (C.read.comp W.subtype)
    (C.injective.comp W.subtype_injective)
  let a := fun p : Fin m × Fin (finrank ℂ W) ↦ C.read (v p.1) (j p.2)
  refine ⟨Set.range a,Set.finite_range _,?_,fun σ hσ hs i ↦ ?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  have he' : e ⟨C.act σ (v i),hσ _ (h i)⟩ = e ⟨v i,h i⟩ := by
    funext l
    rw [he,he]
    change C.read (C.act σ (v i)) (j l) = C.read (v i) (j l)
    rw [C.coord]
    exact hs _ (Set.mem_range_self (f := a) (i,l))
  exact congrArg Subtype.val (e.injective he')

end FiniteHilbert.Coordinates.Transport
