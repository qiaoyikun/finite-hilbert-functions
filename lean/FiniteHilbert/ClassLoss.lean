import FiniteHilbert.RelationLoss
import FiniteHilbert.ParameterBase
import FiniteHilbert.IdealSpectrum
import FiniteHilbert.StabilizerRank

/-!
# From invariant planes to isomorphism classes

A maximum-rank ideal contributes the orbit dimension. A general
stabilizing field contributes at least its complementary dimension.
Hence all field entries disappear from the estimate.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {l : ℕ} {T : Square (embDim H)}

theorem class_loss (h : Shape H r) (k : Subfield ℂ) (hr : r ≤ lastSize H)
    {x : Classes H} (hx : fiberDimension x < embDim H ^ 2 - 1)
    (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1) :
    count k x + l*r ≤ r * lastSize H + l^2/2 := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,ht,hn,hf⟩ := fresh_matrix ⊥ (Set.finite_range (coords (wordMap p)))
    (stabilizer p) (by omega)
  obtain ⟨Z,hz,hc,hu⟩ := relation_loss h ⊥ hr ht hn hl
  have hj := joint_bound ⊥ hz hu
  have hb := (trSize_le ⊥ (entries_finite T)).trans (entries_size T)
  unfold idealRank at he
  have := count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)
  omega

end FiniteHilbert.Terminal.Flow
