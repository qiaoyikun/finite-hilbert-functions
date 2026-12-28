import FiniteHilbert.Grid
import FiniteHilbert.LongArcs
import FiniteHilbert.LongRanks
import FiniteHilbert.Realization

/-! The complete unbounded triangle of isomorphism classes in F4. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Binary.Long

open TwoStrings

variable {t s : ℕ}

theorem label (v : (triangle t).V) : Cell (t+1) (coords 1 t v).1 (coords 1 t v).2 := by
  obtain ⟨a,b,c,d⟩ := bounds 1 t v
  exact ⟨a, by omega,c,d⟩

def diagramAt (B : BasisAt (t+1) s) (h : Tail (t+1) s) :
    (triangle t).V ≃o Classes (hilbert (t+1) s) := by
  let F := fun v : (triangle t).V ↦ rule s (coords 1 t v).1 (coords 1 t v).2
  refine labelIso (fun v ↦ ⟨law B (F v), member B h (label v)⟩) ?_ ?_
  · intro β
    obtain ⟨r,k,c,hc⟩ := exhaustive B h β.val β.property
    obtain ⟨v,hv⟩ := Binary.find 1 t r k c.start (by simpa [Nat.add_comm] using c.width)
      c.positive c.last
    refine ⟨v,?_⟩
    simp only [F,hv]
    exact hc
  intro v w
  rw [grid_order]
  exact ⟨monotone B h (label v) (label w),fun he ↦ down B h (label v) (label w) he.1 he.2⟩

def diagram (ht : 1 ≤ t) (hs : 2*t ≤ s) :
    (triangle t).V ≃o Classes (hilbert (t+1) s) :=
  diagramAt (frame _ _ rfl).some ⟨by omega,by omega⟩

theorem counts (ht : 1 ≤ t) (hs : 2*t ≤ s) :
    Nat.card (Classes (hilbert (t+1) s)) = (t+1)*(t+4)/2 ∧
      coverCount (Classes (hilbert (t+1) s)) = (t+1)^2+(t+1)-1 := by
  rw [Nat.card_congr (diagram ht hs).symm.toEquiv, coverCount_congr (diagram ht hs).symm]
  exact triangle_counts _

end FiniteHilbert.Binary.Long
