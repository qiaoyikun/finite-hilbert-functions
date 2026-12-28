import FiniteHilbert.ScalarSelection
import FiniteHilbert.ConjugateDegree
import Mathlib.FieldTheory.Separable

/-!
# A polynomial describing the fibre

The values of the separating form are the simple roots of a monic
polynomial. For a stable family its coefficients lie in the field
generated over the base by the parameter tuple.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters Polynomial
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype κ] {S : Set (κ → ℂ)}

def equation (h : S.Finite) : ℂ[X] :=
  ∏ x ∈ h.toFinset, (Polynomial.X - C (linear (first h) x))

theorem equation_monic (h : S.Finite) : (equation h).Monic :=
  monic_prod_X_sub_C _ _

theorem equation_separable (h : S.Finite) : (equation h).Separable :=
  separable_prod_X_sub_C_iff'.mpr fun _ hx _ hy ↦
    first_injective h (h.mem_toFinset.mp hx) (h.mem_toFinset.mp hy)

theorem equation_degree (h : S.Finite) : (equation h).natDegree = S.ncard := by
  rw [equation,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp [Set.ncard_eq_toFinset_card S h]

theorem equation_roots (h : S.Finite) (z : ℂ) :
    (equation h).eval z = 0 ↔ ∃ x ∈ S, linear (first h) x = z := by
  simp only [equation,eval_prod,Finset.prod_eq_zero_iff,Set.Finite.mem_toFinset,
    eval_sub,eval_X,eval_C,sub_eq_zero]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

theorem equation_root_unique (h : S.Finite) (z : ℂ) :
    (equation h).eval z = 0 ↔ ∃! x, x ∈ S ∧ linear (first h) x = z := by
  rw [equation_roots]
  refine ⟨?_,fun ⟨x,hx,_⟩ ↦ ⟨x,hx⟩⟩
  rintro ⟨x,hx,he⟩
  exact ⟨x,⟨hx,he⟩,fun y hy ↦ first_injective h hy.1 hx (hy.2.trans he.symm)⟩

variable {k : Subfield ℂ} {R : Fibers.Relation ι κ} {σ : ℂ ≃+* ℂ}

omit [Fintype κ] in
theorem map_fibre (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (hσ : Fixes k ∅ σ) (x : ι → ℂ) :
    (hf (σ ∘ x)).toFinset = (hf x).toFinset.map (mapVector σ.toRingHom) := by
  ext y
  rw [Finset.mem_map,Set.Finite.mem_toFinset]
  constructor
  · intro hy
    refine ⟨σ.symm ∘ y,(hf x).mem_toFinset.mpr ?_,funext fun i ↦ σ.apply_symm_apply _⟩
    have he := conjugate_mem hs hσ.symm _ _ hy
    rwa [show σ.symm ∘ σ ∘ x = x by funext i; simp] at he
  rintro ⟨z,hz,rfl⟩
  exact conjugate_mem hs hσ _ _ ((hf x).mem_toFinset.mp hz)

theorem equation_map (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (hσ : Fixes k ∅ σ) (x : ι → ℂ) :
    (equation (hf x)).map σ.toRingHom = equation (hf (σ ∘ x)) := by
  rw [equation,equation,map_fibre hs hf hσ,first_conjugate hs hf hσ,
    Polynomial.map_prod,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro y _
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact congrArg (fun t ↦ Polynomial.X - C t) (linear_map _ σ y).symm

theorem equation_coeff_mem (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (x : ι → ℂ) (j : ℕ) :
    (equation (hf x)).coeff j ∈ (IntermediateField.adjoin k (Set.range x)).toSubfield := by
  apply mem_generated_iff.mpr
  intro σ hσ
  have he : σ ∘ x = x := funext fun _ ↦ hσ.2 _ (Set.mem_range_self _)
  have hp := equation_map hs hf (hσ.mono (Set.empty_subset _)) x
  rw [he] at hp
  exact (coeff_map σ.toRingHom j).symm.trans (congrArg (fun p ↦ Polynomial.coeff p j) hp)


/-- The polynomial can be read over the field of the parameter tuple itself. -/
theorem equation_lifts (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (x : ι → ℂ) :
    equation (hf x) ∈ Polynomial.lifts (IntermediateField.adjoin k (Set.range x)).toSubfield.subtype := by
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  exact fun n ↦ ⟨⟨_,equation_coeff_mem hs hf x n⟩,rfl⟩

end FiniteHilbert.Codes
