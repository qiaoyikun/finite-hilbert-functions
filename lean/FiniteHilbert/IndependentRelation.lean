import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Choose a spanning independent family and discard zero coefficients in one relation. -/
noncomputable section
open Module
namespace FiniteHilbert.Segre.Compression

variable {K E : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E]

theorem independent_relation [FiniteDimensional K E] (φ : K → E) :
    ∃ (k : ℕ) (t c : Fin k → K) (d : K), Function.Injective t ∧ (∀ i, d ≠ t i) ∧
      (∀ i, c i ≠ 0) ∧ LinearIndependent K (fun i ↦ c i • φ (t i)) ∧
      φ d = -∑ i, c i • φ (t i) := by
  classical
  obtain ⟨ι,s,hi,hs,hl⟩ := exists_linearIndependent' K φ
  letI := hl.finite
  letI := Fintype.ofFinite ι
  obtain ⟨d,hd⟩ := (Set.finite_range s).exists_notMem
  have hm : -φ d ∈ Submodule.span K (Set.range (φ ∘ s)) := by
    rw [hs]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self d))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  let S := {i // c i ≠ 0}
  let e := (Fintype.equivFin S).symm
  let g := (Subtype.val : S → ι) ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hn (i) : c (g i) ≠ 0 := (e i).property
  refine ⟨_,s ∘ g,c ∘ g,d,hi.comp hg,fun i h ↦ hd ⟨g i,h.symm⟩,hn,?_,?_⟩
  · exact (hl.comp g hg).units_smul fun i ↦ Units.mk0 _ (hn i)
  apply neg_injective
  rw [neg_neg,← hc]
  symm
  let f (i : ι) := c i • (φ ∘ s) i
  change ∑ i, f (g i) = ∑ i, f i
  have hz : ∑ i : {i // ¬ c i ≠ 0}, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (congrArg (fun a : K ↦ a • (φ ∘ s) i) (not_not.mp i.property)).trans (zero_smul _ _)
  calc
    _ = ∑ i : S, f i := Equiv.sum_comp e (fun i : S ↦ f i)
    _ = ∑ i, f i := by
      simpa only [hz,add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i ↦ c i ≠ 0) f

end FiniteHilbert.Segre.Compression
