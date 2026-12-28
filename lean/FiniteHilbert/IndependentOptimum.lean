import FiniteHilbert.IndependentOrbits

/-! The least degree and the obstruction to a rational marking. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {hd : 2 ≤ d} {t m : ℕ} {L : Subfield ℂ}

variable (hu : IndependentSupport k u)
  (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hK : L ≤ coefficientField k u)

variable {P : ℕ → Prop} {n : ℕ}

include hu hL hK

theorem IndependentSupport.rational_iff (i : Fin d) :
    Set.range (Marked.vector u i) ⊆ (L : Set ℂ) ↔
      (Marked.vectors u (· = mult u i)).card = 1 := by
  rw [← show ((Marked.vectors u (· = mult u i)) : Set (Vec (d+1))).ncard =
      (Marked.vectors u (· = mult u i)).card by simp,← hu.orbit hL hK,Set.ncard_eq_one]
  constructor
  · intro hf
    refine ⟨_,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (mem_conjugates L _))⟩
    rintro _ ⟨σ,hσ,rfl⟩
    exact Set.mem_singleton_iff.mpr (funext fun j ↦ hσ.1 _ (hf (Set.mem_range_self j)))
  rintro ⟨w,hw⟩ _ ⟨j,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hσ
  have hv : Marked.vector u i = w := hw.le (mem_conjugates L _)
  have he : σ ∘ Marked.vector u i = w := hw.le ⟨σ,hσ,rfl⟩
  exact congrFun (he.trans hv.symm) j

theorem IndependentSupport.rational_large (hs : 5 ≤ distinct u) (i : Fin d) :
    Set.range (Marked.vector u i) ⊆ (L : Set ℂ) ↔
      (Marked.marks u (· = mult u i)).card = 1 := by
  rw [hu.rational_iff hL hK,hu.mark_count hs]

theorem IndependentSupport.best (P : ℕ → Prop) :
    IsLeast (markDegrees L u P) n ↔
      IsLeast ((fun i ↦ (Marked.vectors u (· = mult u i)).card) '' {i | P (mult u i)}) n := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  rw [least_mark_degree ht.1 hL,marked_factor_image,Set.image_image]
  simp only [hu.degree hL hK ht.1]

theorem IndependentSupport.best_large (hs : 5 ≤ distinct u) (P : ℕ → Prop) :
    IsLeast (markDegrees L u P) n ↔
      IsLeast ((fun i ↦ (Marked.marks u (· = mult u i)).card) '' {i | P (mult u i)}) n := by
  rw [hu.best hL hK]
  simp only [hu.mark_count hs]

end FiniteHilbert.BinaryForms
