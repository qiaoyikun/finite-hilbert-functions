import FiniteHilbert.EightCurve

/-! F8 for all three cutoffs. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

namespace ListAt

variable {s : ℕ} (P : ListAt s) (B : FrameAt s)

theorem step (i j) (h : j ∈ P.poset.children i) :
    Degenerates (P.table B i) (P.table B j) := by
  obtain ⟨M,hp,he,hh⟩ := families _ _ (P.steps i j h)
  unfold table
  rw [← he]
  exact closure_of_curve (poly B hp)
    (hh.mono fun _ ht ↦ P.orbit_of_flags B i ht.1 (ht.2 _)) 0

def diagram : P.poset.Vertex ≃o Classes (F s) :=
  let B := (basis s).some
  P.poset.diagram (P.table B) (P.mem_table B) (P.cover B) (P.step B) (P.necessary B)

end ListAt
end FiniteHilbert.Eight
