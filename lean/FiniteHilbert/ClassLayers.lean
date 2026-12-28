import FiniteHilbert.RelationLayers
import FiniteHilbert.ClassLoss

/-!
# Keeping both the matrix and the plane in the parameter count

The same operator controls every choice of j, from one up to the
smaller of the relation and output dimensions.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {u : ℕ} {T : Square (embDim H)}

theorem class_leading (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t s : ℂ) (c : ℕ), ¬ Scalar T ∧
      remainder (induced h.degree T) t s ≤ finrank ℂ ((induced h.degree T).eigenspace t) ∧
      Leading (finrank ℂ ((induced h.degree T).eigenspace t))
        (remainder (induced h.degree T) t s) r (lastSize H) c ∧
      count k x + embDim H ^ 2 ≤ trSize ⊥ (entries T) + c := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,ht,hn,hf⟩ := fresh_matrix ⊥ (Set.finite_range (coords (wordMap p)))
    (stabilizer p) (by omega)
  letI := (forms_size (embDim H) (lastDegree H)).1
  obtain ⟨t,s,c,hu,hl,hc⟩ := relation_leading h ⊥ ht
  refine ⟨T,t,s,c,hn,(remainder_le _ _ _).trans (hu s),hl,?_⟩
  unfold idealRank at he
  have := count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)
  omega

theorem class_layers (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t : ℂ) (c : ℕ), ¬ Scalar T ∧
      Layers (finrank ℂ ((induced h.degree T).eigenspace t)) r (lastSize H) c ∧
      count k x + embDim H ^ 2 ≤ trSize ⊥ (entries T) + c := by
  obtain ⟨T,t,_,c,ht,hv,hl,hc⟩ := class_leading h k hx
  exact ⟨T,t,c,ht,hl.layers hv,hc⟩

theorem simultaneous (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t : ℂ), ¬ Scalar T ∧ ∀ j ≤ min r (lastSize H),
      count k x + embDim H ^ 2 + j * monomialCount (embDim H) (lastDegree H) + j ≤
        trSize ⊥ (entries T) + r * lastSize H +
          j * finrank ℂ ((induced h.degree T).eigenspace t) + j^2 := by
  obtain ⟨T,t,c,ht,hl,hc⟩ := class_layers h k hx
  refine ⟨T,t,ht,fun j hj ↦ ?_⟩
  have := hl.saving (le_min_iff.mp hj).1 (le_min_iff.mp hj).2
  rw [← h.slots,add_comm (lastSize H) r]
  omega

end FiniteHilbert.Terminal.Flow
