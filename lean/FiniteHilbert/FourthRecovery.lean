import FiniteHilbert.FourthPoint
import FiniteHilbert.SlopeFieldMatch

/-! Exclude the fixed points of the nontrivial reorderings of a triple. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def exceptional (A : Vec 3) : Set ℂ :=
  Set.range A ∪ ⋃ π : Equiv.Perm (Fin 3), {x | A ≠ A ∘ π ∧ x ∈ fixedFourth A (A ∘ π)}

theorem exceptional_finite (hA : Function.Injective A) : (exceptional A).Finite := by
  apply (Set.finite_range A).union
  apply Set.finite_iUnion
  intro π
  by_cases he : A = A ∘ π
  · exact Set.finite_empty.subset (fun _ h ↦ (h.1 he).elim)
  exact (fixed_finite (triple_of_injective hA) (triple_of_injective (hA.comp π.injective)) he).subset
    (fun _ h ↦ h.2)

theorem ordered_fixed (hA : Function.Injective A) (hs : StableScalars k (Set.range A))
    (hx : x ∈ k) (hn : x ∉ exceptional A) (hσ : Fixes k ∅ σ)
    (hm : σ ∘ fourth A x ∈ images (fourth A x)) : σ ∘ fourth A x = fourth A x := by
  have hsub : Set.range (σ ∘ A) ⊆ Set.range A := by
    rintro _ ⟨i,rfl⟩
    exact hs (Set.mem_range_self i) hσ
  obtain ⟨π,hπ⟩ := perm_of_subset (σ.injective.comp hA) hsub
  have he : A = σ ∘ A := by
    by_contra hc
    apply hn
    refine .inr (Set.mem_iUnion.mpr ⟨π,?_⟩)
    change A ≠ A ∘ π ∧ x ∈ fixedFourth A (A ∘ π)
    rw [hπ]
    refine ⟨hc,?_⟩
    have ho := cross_of_images hm 0 1 2 3
    change Cross (A 0) (A 1) (A 2) x (σ (A 0)) (σ (A 1)) (σ (A 2)) (σ x) at ho
    rw [hσ.1 _ hx] at ho
    exact ho
  funext i
  fin_cases i
  · exact congrFun he.symm 0
  · exact congrFun he.symm 1
  · exact congrFun he.symm 2
  exact hσ.1 _ hx

theorem fourth_recovery (hA : Function.Injective A) (hs : StableScalars k (Set.range A))
    (hx : x ∈ k) (hn : x ∉ exceptional A) (ht : Gives (fourth A x) t) :
    t.val.getD 0 ∈ k ∧ slopeField k t = adjoin k (Set.range A) := by
  refine ⟨ht.rational (fourth_stable hs hx),ht.exact_field ?_
    (fun _ ↦ ordered_fixed hA hs hx hn) ?_⟩
  · rw [fourth_range]
    exact Set.insert_subset (base_mem _ hx) (subset_adjoin _ _)
  rw [fourth_range]
  exact adjoin.mono k _ _ (Set.subset_insert _ _)

end FiniteHilbert.Segre.Four.Chart
