import FiniteHilbert.SingleOutputFrame
import FiniteHilbert.ScalarTerminalBound

/-!
# All presentation orbits on the binary single-output locus have dimension one to three
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Presentation
namespace FiniteHilbert.ScalarTail

theorem output_bounds {d : ℕ} (hd : 2 ≤ d) (a : Classes (profile 2 d 1)) :
    1 ≤ fiberDimension a ∧ fiberDimension a ≤ 3 := by
  obtain ⟨c,hc⟩ := terminal_models hd a.out.property
  have hm := hc.mem_X a.out.property
  have he : a = ofLaw (H := profile 2 d 1) ⟨_,hm⟩ :=
    (eq_ofLaw_iff _ _).mpr ((isomorphic_iff_lawOrbit (rep_models a) hc).mp ⟨AlgEquiv.refl⟩)
  rw [he]
  exact terminal_bounds (terminalFrame hd) c hd (emb 2 1 hd) hm

end FiniteHilbert.ScalarTail
