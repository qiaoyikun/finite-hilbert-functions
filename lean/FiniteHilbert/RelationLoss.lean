import FiniteHilbert.StablePlaneCost
import FiniteHilbert.FormTransport
import FiniteHilbert.SolutionParameters
import FiniteHilbert.PresentationField
import FiniteHilbert.TerminalNumerics
import FiniteHilbert.ChangeBase

/-!
# Parameter loss for a terminal relation plane

A stabilizing nonscalar field gives two bounds on the parameters of a
plane. Here we use its invariant images, keeping the field coefficients
in the parameter count until the final cancellation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {l : ℕ} {T : Square (embDim H)}

theorem relation_loss (h : Shape H r) (k : Subfield ℂ) (hr : r ≤ lastSize H)
    (ht : T ∈ stabilizer a) (hn : ¬ Scalar T)
    (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + l*r ≤ r * lastSize H + l^2/2 ∧
      ∀ σ, Fixes (fieldOf k (entries T)) Z σ → twistPoint σ a = a := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let C := formTransport (embDim H) (lastDegree H)
  have hm : ∀ σ, Fixes k (entries T) σ → C.commutes (induced h.degree T) σ :=
    fun σ hσ ↦ induced_commutes h.degree T σ (fun i j ↦ hσ.2 _ ⟨(i,j),rfl⟩)
  have hv : finrank ℂ (Forms (embDim H) (lastDegree H)) = r + lastSize H :=
    (forms_size _ _).2.trans (h.slots.symm.trans (add_comm _ _))
  obtain ⟨Z,hz,hb,hf⟩ := C.plane_parameters (induced_preserves T h ht)
    (eigenspace_bound h.degree T hn) hm hl hv (relations_dim h a) hr
  exact ⟨Z,hz,hb,fun σ hσ ↦ stable_relations h (hf σ hσ)⟩

theorem joint_bound (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (h : ∀ σ, Fixes (fieldOf k (entries T)) Z σ → twistPoint σ a = a) :
    trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + Z.ncard := by
  let K := fieldOf k (entries T ∪ Z)
  have hu : StableOver K a := by
    intro σ hσ
    apply h
    exact ⟨fun z hm ↦ hσ.1 z (fieldOf_mono k Set.subset_union_left hm),
      fun z hm ↦ hσ.1 z (subset_fieldOf k _ (.inr hm))⟩
  have hsub : Set.range (coords (wordMap a)) ∪ entries T ⊆ K :=
    Set.union_subset (stable_coordinates_iff.mp hu) (fun _ hm ↦ subset_fieldOf k _ (.inl hm))
  have hf := (entries_finite T).union hz
  have he := trSize_le_of_subset k hf hsub
  rw [← trSize_tower k (entries_finite T) hz] at he
  exact he.trans (Nat.add_le_add_left (trSize_le (fieldOf k _) hz) _)

end FiniteHilbert.Terminal.Flow
