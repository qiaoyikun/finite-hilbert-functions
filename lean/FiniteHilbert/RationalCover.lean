import FiniteHilbert.RationalDomains
import FiniteHilbert.DefiningConstants
import FiniteHilbert.ConstructibleCompact

/-!
# A finite list of fractions for a constructible partial function

Single-valuedness forces each value to belong to the field generated
by the inputs. A countable subfield of definition and the finite
cover lemma turn the pointwise expressions into a finite list.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {R : Fibers.Relation ι κ}

theorem Stable.value_mem (h : Stable k ∅ (Fibers.graph R)) (hu : ∀ x, (R x).Subsingleton)
    {x : ι → ℂ} {y : κ → ℂ} (hy : y ∈ R x) (j : κ) :
    y j ∈ IntermediateField.adjoin k (Set.range x) := by
  apply mem_generated_iff.mpr
  intro σ hσ
  have hs : σ ∘ x = x := funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  have ht : σ ∘ y ∈ R (σ ∘ x) :=
    h σ (hσ.mono (Set.empty_subset _)) (Sum.elim x y) hy
  rw [hs] at ht
  exact congrFun (hu x ht hy) j

variable [Fintype ι] [Fintype κ]

theorem DefinedOver.rational_cover (h : DefinedOver k (Fibers.graph R))
    (hu : ∀ x, (R x).Subsingleton) :
    ∃ s : Finset (Ratios k ι κ), ∀ x y, y ∈ R x → ∃ f ∈ s, f.Matches x y := by
  classical
  obtain ⟨L,hl,hc,hs⟩ := h.small_base
  letI : Countable (Ratios L ι κ) := Ratios.countable L
  let U (f : Ratios L ι κ) := (Fibers.graph R)ᶜ ∪ Fibers.graph (fun x ↦ {y | f.Matches x y})
  have hc' (f : Ratios L ι κ) : ConstructibleSet (U f) :=
    h.constructible.compl.union f.matches_defined.constructible
  have he (z : ι ⊕ κ → ℂ) : ∃ f, z ∈ U f := by
    by_cases hz : z ∘ Sum.inr ∈ R (z ∘ Sum.inl)
    · obtain ⟨f,hf⟩ := Ratios.exists_matches (hs.value_mem hu hz)
      exact ⟨f,.inr hf⟩
    exact ⟨0,.inl hz⟩
  obtain ⟨s,ht⟩ := Uniform.finite_cover hc' he
  refine ⟨s.image (Ratios.extend hl),fun x y hy ↦ ?_⟩
  obtain ⟨f,hf,hr⟩ := ht (Sum.elim x y)
  exact ⟨_,Finset.mem_image_of_mem _ hf,
    (Ratios.matches_extend hl f).mpr (hr.resolve_left fun hn ↦ hn hy)⟩

end FiniteHilbert.Parameters
