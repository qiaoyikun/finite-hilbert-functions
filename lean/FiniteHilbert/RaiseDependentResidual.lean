import FiniteHilbert.OneIndexAllResiduals
import FiniteHilbert.PresentedResidualChart
import FiniteHilbert.IsolateLabel

/-! Raise the selected index even when the lower residual has dependent outputs. -/
noncomputable section
open HilbertModality
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {R : Projection s 2} {N : Blocks ℂ}

theorem raise_dependent (hy : y ∈ dependentSet n (P ++ [k]) s) (hd : s = r+2) :
    ∃ x ∈ indexSet n (P ++ [k+1]) r, y < x := by
  obtain ⟨H,h,hn⟩ := hy
  obtain ⟨R,N,hr,g,hN⟩ := h.in_chart
  apply (raise_record_iff hr (N := N) ⟨g,hN⟩ hd).mpr
  by_contra! he
  exact hn ((h.independent hr).mpr ((Segre.onto_iff g).mpr
    (hN.nonscalar.mp (Collision.admissible_of_two hN.pos (by omega)))))

theorem dependent_below_raised (hx : x ∈ indexSet n (P ++ [k+1]) r)
    (hy : y ∈ dependentSet n (P ++ [k]) s) (hd : s = r+2) (hr : r ≤ 1) : y < x := by
  obtain ⟨w,hw,he⟩ := raise_dependent hy hd
  exact tiny_unique n _ hr hw hx ▸ he

end FiniteHilbert.Segre.Kronecker
