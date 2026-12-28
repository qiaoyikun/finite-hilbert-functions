import FiniteHilbert.CoordinatePlanes

/-!
# Finitely many parameters for a constructible set

Automorphisms fixing the constants in a Boolean description preserve
the whole set. In particular there is always a countable such base.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} (k : Subfield ℂ)

theorem polynomial_parameters (p : MvPolynomial ι ℂ) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ σ, Fixes k B σ → ∀ x : ι → ℂ,
      MvPolynomial.eval (σ ∘ x) p = σ (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c},Set.finite_singleton c,fun σ hσ x ↦ ?_⟩
    simp only [MvPolynomial.eval_C,hσ.2 c (Set.mem_singleton c)]
  | add p q hp hq =>
    obtain ⟨B,hB,ep⟩ := hp
    obtain ⟨C,hC,eq⟩ := hq
    refine ⟨B ∪ C,hB.union hC,fun σ hσ x ↦ ?_⟩
    rw [map_add,ep σ (hσ.mono Set.subset_union_left),eq σ (hσ.mono Set.subset_union_right),
      map_add,map_add]
  | mul_X p i hp =>
    obtain ⟨B,hB,ep⟩ := hp
    refine ⟨B,hB,fun σ hσ x ↦ ?_⟩
    rw [map_mul,ep σ hσ,map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
    rfl

variable [Fintype ι] {S : Set (ι → ℂ)}

theorem finite_parameters (hs : ConstructibleSet S) :
    ∃ B : Set ℂ, B.Finite ∧ Stable k B S := by
  apply hs.induction_on (P := fun T ↦ ∃ B : Set ℂ, B.Finite ∧ Stable k B T)
  · intro p
    obtain ⟨B,hB,h⟩ := polynomial_parameters k p
    refine ⟨B,hB,fun σ hσ x hx ↦ ?_⟩
    change MvPolynomial.eval x p = 0 at hx
    change MvPolynomial.eval _ _ = 0
    rw [h σ hσ x,hx,map_zero]
  · exact ⟨∅,Set.finite_empty,fun _ _ _ _ ↦ trivial⟩
  · rintro U V ⟨B,hB,h⟩ ⟨C,hC,g⟩
    exact ⟨B ∪ C,hB.union hC,fun σ hσ x hx ↦ ⟨h σ (hσ.mono Set.subset_union_left) x hx.1,
      g σ (hσ.mono Set.subset_union_right) x hx.2⟩⟩
  · rintro U V ⟨B,hB,h⟩ ⟨C,hC,g⟩
    exact ⟨B ∪ C,hB.union hC,fun σ hσ x hx ↦ Or.imp
      (h σ (hσ.mono Set.subset_union_left) x) (g σ (hσ.mono Set.subset_union_right) x) hx⟩
  rintro U ⟨B,hB,h⟩
  exact ⟨B,hB,fun _ hσ _ hx hy ↦ hx ((h.iff hσ).mp hy)⟩

theorem countable_base (hs : ConstructibleSet S) :
    ∃ K : Subfield ℂ, Countable K ∧ Stable K ∅ S := by
  letI := prime_countable
  obtain ⟨B,hB,h⟩ := finite_parameters ⊥ hs
  refine ⟨fieldOf ⊥ B,(field_countable ⊥ hB.countable).to_subtype,fun σ hσ ↦ h σ ?_⟩
  exact ⟨fun z hz ↦ hσ.1 z (base_le ⊥ _ hz),fun z hz ↦ hσ.1 z (subset_fieldOf _ _ hz)⟩

end FiniteHilbert.Parameters
