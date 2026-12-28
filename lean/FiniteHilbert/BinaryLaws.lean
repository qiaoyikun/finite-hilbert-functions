import FiniteHilbert.BinaryBasis
import FiniteHilbert.BinaryInputs

/-!
# Two explicit laws for a monic input
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.ScalarTail
open FiniteHilbert.SingleBinary
namespace FiniteHilbert.BinaryForms

variable {d : ℕ}

variable (hd : 2 ≤ d) (t : ℕ → ℂ)

def replacement : Vec (radicalDim (relations d)) :=
  -(∑ i : Fin d, weight d t (i.val+1) • relBasis hd (mixedTop i))

def relationLaw := SingleBinary.product (relBasis hd) (replacement hd t)
def outputLaw := law (terminalFrame hd) t

theorem relation_models : ModelsLaw (atRelation hd t).out.val (relationLaw hd t) := by
  obtain ⟨x,y,hg,he⟩ := (atRelation_iff hd (t := t)).mp rfl
  have ha := (atRelation hd t).out.property
  have hn : maximal (atRelation hd t).out.val ^ (deg (suffix d)+1) = ⊥ :=
    ha.2.2.1
  rw [deg_suffix hd] at hn
  refine SingleBinary.models (relBasis hd) _ ha hg hn ?_
  simp only [replacement,map_neg,map_sum,map_smul,read_basis,mixedTop_x,mixedTop_y]
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem output_models : ModelsLaw (atOutput hd t).out.val (outputLaw hd t) := by
  obtain ⟨x,y,h⟩ := output_presented hd t
  exact h.models _ (atOutput hd t).out.property hd le_rfl

def relationLocus : Locus (relations d) :=
  ⟨relationLaw hd t,(relation_models hd t).mem_X (atRelation hd t).out.property⟩

def outputLocus : Locus (outputs d) :=
  ⟨outputLaw hd t,(output_models hd t).mem_X (atOutput hd t).out.property⟩

theorem relation_ofLaw : atRelation hd t = ofLaw (relationLocus hd t) :=
  (eq_ofLaw_iff _ _).mpr ((isomorphic_iff_lawOrbit (rep_models _) (relation_models hd t)).mp
    ⟨AlgEquiv.refl⟩)

theorem output_ofLaw : atOutput hd t = ofLaw (outputLocus hd t) :=
  (eq_ofLaw_iff _ _).mpr ((isomorphic_iff_lawOrbit (rep_models _) (output_models hd t)).mp
    ⟨AlgEquiv.refl⟩)

end FiniteHilbert.BinaryForms
