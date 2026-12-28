import FiniteHilbert.ImageHeights
import FiniteHilbert.RelationLoss

/-!
# The invariant-image costs for a relation space
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {u : ℕ} {T : Square (embDim H)}

theorem relation_leading (h : Shape H r) (k : Subfield ℂ) (ht : T ∈ stabilizer a) :
    let D := induced h.degree T
    ∃ t s c, (∀ i, finrank ℂ (D.eigenspace i) ≤ finrank ℂ (D.eigenspace t)) ∧
      Leading (finrank ℂ (D.eigenspace t)) (remainder D t s) r (lastSize H) c ∧
      trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + c := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let C := formTransport (embDim H) (lastDegree H)
  have hm : ∀ σ, Fixes k (entries T) σ → C.commutes (induced h.degree T) σ :=
    fun σ hσ ↦ induced_commutes h.degree T σ (fun i j ↦ hσ.2 _ ⟨(i,j),rfl⟩)
  have hv : finrank ℂ (Forms (embDim H) (lastDegree H)) = r + lastSize H :=
    (forms_size _ _).2.trans (h.slots.symm.trans (add_comm _ _))
  letI : Nontrivial (Forms (embDim H) (lastDegree H)) :=
    finrank_pos_iff.mp (by rw [hv]; have := h.positive_last; omega)
  obtain ⟨t,s,he,hu,hu'⟩ := widest_pair (induced h.degree T)
  obtain ⟨c,Z,hz,hs,hl,hf⟩ := C.first_layers (induced_preserves T h ht)
    he hu' hm hv (relations_dim h a)
  refine ⟨t,s,c,hu,hl,?_⟩
  exact (joint_bound (a := a) (T := T) k hz
    (fun σ hσ ↦ stable_relations h (hf σ hσ))).trans (Nat.add_le_add_left hs _)

theorem relation_layers (h : Shape H r) (k : Subfield ℂ) (ht : T ∈ stabilizer a)
    (hu : ∀ s, finrank ℂ ((induced h.degree T).eigenspace s) ≤ u) :
    ∃ c, Layers u r (lastSize H) c ∧
      trSize k (Set.range (coords (wordMap a)) ∪ entries T) ≤ trSize k (entries T) + c := by
  obtain ⟨t,s,c,hm,hl,hc⟩ := relation_leading h k ht
  exact ⟨c,(hl.layers ((remainder_le _ _ _).trans (hm s))).widen (hu t),hc⟩

end FiniteHilbert.Terminal.Flow
