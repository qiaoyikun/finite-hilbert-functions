import FiniteHilbert.ExceptionalRoot

/-! Exact closure of the projective orbit of a tuple in the affine chart. -/
noncomputable section
open HilbertModality Filter
namespace FiniteHilbert.BinaryForms

open scoped Classical Topology
variable {n : ℕ} {u v : Vec n} {a b c : ℂ}

theorem exception_limit (u : Vec n) (a b c : ℂ) :
    Limit (images u) (exception a b c ∘ u) := by
  by_cases hn : b = c
  · subst b
    simpa [exception,Function.comp_def] using constant_limit u c
  rw [← collapse_zero]
  apply tuple_limit _ (collapse_continuous ..)
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, t+(u i-a) ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases h : u i = a
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using (show t ≠ 0 from ht)
    have hc : ContinuousAt (fun t : ℂ ↦ t+(u i-a)) 0 :=
      continuousAt_id.add continuousAt_const
    exact (hc.eventually_ne (by simpa using sub_ne_zero.mpr h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he] with t ht he
  exact collapse_image hn ht he

theorem ordered_limit_iff :
    Limit (images u) v ↔ v ∈ images u ∨ Constant v ∨ SplitAt u v := by
  refine ⟨ordered_limit,?_⟩
  rintro (hv | hc | ⟨j,c,_,he⟩)
  · exact fun _ hp ↦ hp v hv
  · cases isEmpty_or_nonempty (Fin n) with
    | inl h =>
      rw [show v = (fun _ ↦ (0 : ℂ)) from funext fun i ↦ isEmptyElim i]
      exact constant_limit u _
    | inr h =>
      obtain ⟨j⟩ := h
      rw [show v = (fun _ ↦ v j) from funext fun i ↦ hc i j]
      exact constant_limit u _
  have hv : v = exception (u j) (v j) c ∘ u := funext he
  exact hv.symm ▸ exception_limit u (u j) (v j) c

end FiniteHilbert.BinaryForms
