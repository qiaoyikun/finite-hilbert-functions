import FiniteHilbert.FourSingularModel
import FiniteHilbert.DualTopology

/-! The resulting isomorphism classes on both sides of quadratic duality. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def point : Classes [1,4,2] := ofLaw ⟨law model,mem (by decide) (by decide) onto⟩

theorem representative : law model ∈ orbit point :=
  law_in_orbit (H := [1,4,2]) ⟨law model,mem (by decide) (by decide) onto⟩

def polar : Classes [1,4,2] ≃o Classes [1,4,8] :=
  dualOrderIso (by decide) (by decide) (by decide) (by decide)

theorem polar_pair (a : Classes [1,4,2]) : DualPair a (polar a) :=
  dual_spec (by decide) (by decide) (by decide) _

theorem point_iff (a : Classes [1,4,2]) :
    a = point ↔ ∃ A : Projection 4 2,
      law A ∈ orbit a ∧ Singular A ∧ Function.Injective (tensor A) := by
  constructor
  · rintro rfl
    exact ⟨model,representative,singular,essential⟩
  rintro ⟨A,ha,h,hi⟩
  exact unique (Or.inr rfl) ha representative h singular hi essential

theorem polar_iff (b : Classes [1,4,8]) :
    b = polar point ↔ ∃ (a : Classes [1,4,2]) (A : Projection 4 2),
      DualPair a b ∧ law A ∈ orbit a ∧ Singular A ∧ Function.Injective (tensor A) := by
  constructor
  · rintro rfl
    exact ⟨point,model,polar_pair _,representative,singular,essential⟩
  rintro ⟨a,A,ha,hA,h,hi⟩
  exact dual_unique ha (polar_pair point) (Or.inr rfl) hA representative h singular hi essential

end FiniteHilbert.SingularPencil.FourVariables
