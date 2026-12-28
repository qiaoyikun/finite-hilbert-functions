import FiniteHilbert.PencilFrames
import FiniteHilbert.SegreSimple

/-! Identifying the class of a family directly from its chains. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {A : Projection 4 2} {L M : Blocks ℂ} {a b c : ℂ} {i : Fin 12}

theorem Fits.perm (h : Fits A L) (p : L.Perm M) : Fits A M := by
  obtain ⟨k,hL⟩ := h
  exact ⟨k,hL.perm p⟩

theorem Fits.row (h : Fits A (table i)) : law A ∈ FiniteHilbert.orbit (discrete i) :=
  h.orbit (table_represents i) (Match.refl _)

theorem Fits.label (h : Fits A L) (hc : Classified L) (hs : score L = scores i) :
    law A ∈ FiniteHilbert.orbit (discrete i) := by
  obtain ⟨j,hj⟩ := hc
  have he : i = j := score_injective (hs.symm.trans (hj.score_eq.trans (table_score j)))
  exact he.symm ▸ h.orbit (table_represents j) hj

theorem Fits.distinct {u : Vec 4} (h : Fits A (singles u)) (hu : Function.Injective u) :
    law A ∈ FiniteHilbert.orbit (simple hu) :=
  h.orbit (simple_represents hu) (Match.refl _)

theorem Fits.row0 (h : Fits A [(a,2),(b,1),(c,1)]) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    law A ∈ FiniteHilbert.orbit (discrete 0) := by
  refine h.label (class_0 hab hac hbc) ?_
  change score _ = (6,6)
  norm_num [hab,Ne.symm hab,hac,Ne.symm hac,hbc,Ne.symm hbc]

theorem Fits.row1 (h : Fits A [(a,3),(b,1)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 1) := by
  refine h.label (class_1 hab) ?_
  change score _ = (10,10)
  norm_num [hab,Ne.symm hab]

theorem Fits.row2 (h : Fits A [(a,2),(b,2)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 2) := by
  refine h.label (class_2 hab) ?_
  change score _ = (8,8)
  norm_num [hab,Ne.symm hab]

theorem Fits.row3 (h : Fits A [(a,1),(a,1),(b,1),(c,1)]) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    law A ∈ FiniteHilbert.orbit (discrete 3) := by
  refine h.label (class_3 hab hac hbc) ?_
  change score _ = (4,6)
  norm_num [hab,Ne.symm hab,hac,Ne.symm hac,hbc,Ne.symm hbc]

theorem Fits.row5 (h : Fits A [(a,2),(a,1),(b,1)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 5) := by
  refine h.label (class_5 hab) ?_
  change score _ = (6,10)
  norm_num [hab,Ne.symm hab]

theorem Fits.row6 (h : Fits A [(a,2),(b,1),(b,1)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 6) := by
  refine h.label (class_6 hab) ?_
  change score _ = (6,8)
  norm_num [hab,Ne.symm hab]

theorem Fits.row8 (h : Fits A [(a,1),(a,1),(b,1),(b,1)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 8) := by
  refine h.label (class_8 hab) ?_
  change score _ = (4,8)
  norm_num [hab,Ne.symm hab]

theorem Fits.row9 (h : Fits A [(a,1),(a,1),(a,1),(b,1)]) (hab : a ≠ b) :
    law A ∈ FiniteHilbert.orbit (discrete 9) := by
  refine h.label (class_9 hab) ?_
  change score _ = (4,10)
  norm_num [hab,Ne.symm hab]

end FiniteHilbert.Segre.Four
