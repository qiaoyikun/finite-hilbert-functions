import FiniteHilbert.DiagonalScalars
import FiniteHilbert.DiagonalPairs

/-!
# Intermediate numbers of relations in every degree at least two
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}


def coded (H : HF) (r : ℕ) := (diagonal H).comp (code r (embDim H))

theorem diagonal_test (hr : 2 ≤ r) (hn : r < embDim H) :
    DiagonalTest hd (LinearMap.range (coded H r)) := by
  intro T hT
  have he (a : Fin r) : ∃ c : Vec r,
      diagonal H (code r (embDim H) c) =
        variation hd (code r (embDim H) (basisVector a)) T :=
    hT _ ⟨basisVector a,rfl⟩
  have hoff (i j : Fin (embDim H)) (hij : i ≠ j) : T i j = 0 := by
    refine separate_columns hr hij (y := T j i) (fun a ↦ ?_)
    obtain ⟨c,hc⟩ := he a
    have hx := congrArg (cross H 1 i j) hc
    rw [cross_diagonal hd 1 hij,cross_variation hd 1 hij,code_axis,code_axis] at hx
    simpa using hx.symm
  have hw (a : Fin r) : ∃ c, ∀ i, code r (embDim H) c i = coefficient a i * T i i := by
    obtain ⟨c,hc⟩ := he a
    refine ⟨c,fun i ↦ ?_⟩
    have hx := congrArg (sample (basisVector i)) hc
    rwa [axis_diagonal hd,axis_variation,code_axis] at hx
  obtain ⟨t,ht⟩ := constant_weights (w := fun i ↦ T i i) (by omega) hn hw
  refine ⟨t,fun i ↦ ?_⟩
  funext j
  by_cases hij : i = j
  · subst j; simpa [axis_delta] using ht i
  simp [hoff _ _ hij,axis_delta,Ne.symm hij]

theorem coded_plane (hr : 2 ≤ r) (hn : r < embDim H) :
    ∃ S : Submodule ℂ (W H), finrank ℂ S = r ∧ DiagonalTest hd S := by
  refine ⟨LinearMap.range (coded H r),?_,diagonal_test hd hr hn⟩
  have hi : Function.Injective (coded H r) :=
    (diagonal_injective hd).comp (code_inj hn.le)
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

end FiniteHilbert.Terminal
