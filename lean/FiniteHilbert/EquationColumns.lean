import FiniteHilbert.EquationMotion

/-! The equation and its n² elementary variable changes span the affine motion space. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} (h : Shape H 1) {z : W H}

abbrev Slot (n : ℕ) := Option (Fin n × Fin n)

def directions {n : ℕ} : Slot n → Square n × ℂ
  | none => (0,1)
  | some (i,j) => (Pi.single i (basisVector j),0)

theorem decompose {n : ℕ} (T : Square n) :
    ∑ i, ∑ j, T i j • (Pi.single i (basisVector j) : Square n) = T := by
  funext a b
  simp [Finset.sum_apply,Pi.single_apply,basisVector,ite_apply]

theorem span_directions (n : ℕ) :
    Submodule.span ℂ (Set.range (directions (n := n))) = ⊤ := by
  apply top_unique
  rintro ⟨T,c⟩ _
  have he : (T,c) = c • directions none +
      ∑ i, ∑ j, T i j • directions (some (i,j)) := by
    ext
    · have hh := decompose T
      simpa [directions,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply] using
        congrFun (congrFun hh.symm _ ) _
    simp [directions,Prod.snd_sum]
  rw [he]
  have hm (i : Slot n) : directions i ∈ Submodule.span ℂ (Set.range directions) :=
    Submodule.subset_span (Set.mem_range_self _)
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (hm _))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hm _))

def column (z : W H) : Slot (embDim H) → W H := augmented h z ∘ directions

theorem span_columns (z : W H) :
    Submodule.span ℂ (Set.range (column h z)) = LinearMap.range (augmented h z) := by
  rw [column,Set.range_comp,← Submodule.map_span,span_directions,Submodule.map_top]

theorem sampled_rank {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (L : W H →ₗ[ℂ] Y) (hl : Function.Injective L) (hz : z ≠ 0) :
    finrank ℂ (Submodule.span ℂ (Set.range (L ∘ column h z))) =
      fiberDimension (h.point hz) + 1 := by
  rw [Set.range_comp,← Submodule.map_span,span_columns,
    ← (Submodule.equivMapOfInjective _ hl _).finrank_eq,affine_rank h hz]

end FiniteHilbert.Terminal.Flow
