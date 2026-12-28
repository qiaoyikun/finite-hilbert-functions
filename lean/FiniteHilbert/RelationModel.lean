import FiniteHilbert.SingleBinary
import FiniteHilbert.RelationClasses

/-!
# A fixed monomial frame for the complementary class

The four coefficients agree with those used in the functional chart,
with the binomial factors restored when solving for x^4.
-/

noncomputable section
open HilbertModality FiniteHilbert.ScalarTail FiniteHilbert.SingleBinary
namespace FiniteHilbert.TerminalQuartic.Relation

def basis : Base 4 (radicalDim K) :=
  (Pi.basisFun ℂ _).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Index 4) =
      Fintype.card (Fin (radicalDim K)) by decide)).symm

def lastIndex (i : Fin 4) : Index 4 := .inr ⟨3,i⟩

def replacement (c : Coeff) : Vec (radicalDim K) :=
  (-(4*c 1)) • basis (lastIndex 0) + (-(6*c 2)) • basis (lastIndex 1) +
    (-(4*c 3)) • basis (lastIndex 2) + (-c 4) • basis (lastIndex 3)

def lawOf (c : Coeff) : Law (radicalDim K) := product basis (replacement c)

theorem read_replacement (A : LocalModel) (x y : A.carrier) (q : Q)
    (h : value q.unit x y = 0) :
    ScalarTail.read basis A x y (replacement q.coeff) = x^4 := by
  simp only [replacement,map_add,map_smul,ScalarTail.read_basis]
  change (-(4*q.coeff 1)) • (x^3*y^1) + (-(6*q.coeff 2)) • (x^2*y^2) +
    (-(4*q.coeff 3)) • (x^1*y^3) + (-q.coeff 4) • (x^0*y^4) = x^4
  simp [value,Q.unit,Algebra.smul_def] at h
  simp [Q.coeff,Algebra.smul_def]
  linear_combination -h

theorem law_models {a : Classes H} {q : Q} (ha : Has a.out.val q) (hn : q.a ≠ 0) :
    ModelsLaw (pair.dual a).out.val (lawOf q.coeff) := by
  obtain ⟨_,x,y,hg,h⟩ := dual_iff.mpr ((unit_iff hn).mpr ha)
  have he := (pair.dual a).out.property
  exact SingleBinary.models basis _ he hg he.2.2.1 (read_replacement _ x y q h)

end FiniteHilbert.TerminalQuartic.Relation
