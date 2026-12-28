import FiniteHilbert.AntipodalArithmetic
import FiniteHilbert.MarkSplitting

/-! Every individual mark already generates the splitting field of all
the marks in the paired examples over real subfields. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {x y : ℂ}
variable {ι κ : Type}
open Complex
open Moments
variable {t : ℕ} {P : ℕ → Prop}

theorem sample_of_coordinates (hc : Set.range u ⊆ (k : Set ℂ)) (t : ℕ) (i : Fin d) :
    sample u t i ∈ k := by
  apply sample_mem _ t
  rintro _ ⟨j,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hs
  have he : σ ∘ u = u := funext fun l ↦ hs.1 _ (hc (Set.mem_range_self l))
  exact congrFun ((Marked.vector_map σ u i).symm.trans (congrArg (Marked.vector · i) he)) j

variable (hk : k ≤ realBase) (hc : Set.range u ⊆ withI k)
    (ha : FreeCorrection u) (ht : TrivialSymmetry u) (hd : 2 ≤ d) (hs : Separates u t)

include hk hc ha ht hd hs

theorem paired_generator (i : Fin d) :
    IntermediateField.adjoin k {sample u t i} = withI k := by
  obtain ⟨hf,he⟩ := withI_degree hk
  apply IntermediateField.eq_of_le_of_finrank_eq
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (sample_of_coordinates (k := (withI k).toSubfield) hc t i))
  rw [IntermediateField.adjoin.finrank (sample_integral (paired_moduli hk hc ha hd).le _ _),
    paired_factors hk hc ha hd ht hs i,he]

theorem paired_splitting (hP : ∃ i, P (mult u i)) :
    markField k u t P = withI k := by
  obtain ⟨i,hi⟩ := hP
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_piece.mp hz
    exact sample_of_coordinates (k := (withI k).toSubfield) hc _ j
  rw [← paired_generator hk hc ha ht hd hs i]
  exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr
    (mem_piece.mpr ⟨i,hi,rfl⟩))

end FiniteHilbert.BinaryForms.Ordered
