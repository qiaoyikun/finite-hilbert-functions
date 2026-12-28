import FiniteHilbert.RelationDiagram
import FiniteHilbert.TerminalHomogeneous

/-!
# The coefficient convention for a single quartic relation

The binomial factors arise from pairing with fourth powers.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Terminal MvPolynomial
namespace FiniteHilbert.TerminalQuartic.Relation

def value {A : Type} [CommRing A] [Algebra ℂ A] (q : Q) (x y : A) : A :=
  q.a • (x^4) + (4*q.b) • (x^3*y) + (6*q.c) • (x^2*y^2) +
    (4*q.d) • (x*y^3) + q.e • (y^4)

def form (q : Q) : HilbertModality.Poly 2 := value q (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem homogeneous (q : Q) : (form q).IsHomogeneous 4 := by
  have hx := isHomogeneous_X ℂ (0 : Fin 2)
  have hy := isHomogeneous_X ℂ (1 : Fin 2)
  simp only [form,value,Algebra.smul_def,algebraMap_eq]
  repeat' apply IsHomogeneous.add
  · exact (hx.pow 4).C_mul _
  · exact ((hx.pow 3).mul hy).C_mul _
  · exact ((hx.pow 2).mul (hy.pow 2)).C_mul _
  · exact (hx.mul (hy.pow 3)).C_mul _
  exact (hy.pow 4).C_mul _

def relation (q : Q) : W K := homogeneousEquiv K ⟨form q,homogeneous q⟩

theorem evaluate (q : Q) (v : Vec 2) :
    sample (H := K) v (relation q) = (q.change (v 0) (v 1) 0 0).a := by
  rw [relation,sample_form]
  change aeval v (form q) = _
  simp only [form,value,map_add,map_smul,map_pow,map_mul,aeval_X,smul_eq_mul,Q.change]
  ring

theorem on_power (q : Q) (v : Vec 2) :
    pair.polar (purePower H v) (relation q) = (q.change (v 0) (v 1) 0 0).a := by
  rw [pair.polar_symm,pair.flip.polar_power]
  exact evaluate q v


theorem map_relation {A : Type} [CommRing A] [Algebra ℂ A]
    (π : Trunc K →ₐ[ℂ] A) (q : Q) :
    π (relation q).val = value q (π (truncVar K (0 : Fin 2))) (π (truncVar K (1 : Fin 2))) := by
  change π (proj K (form q)) = _
  simp only [form,value,map_add,map_smul,map_pow,map_mul]
  rfl

end FiniteHilbert.TerminalQuartic.Relation
