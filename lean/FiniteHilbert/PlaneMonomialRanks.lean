import FiniteHilbert.TerminalMonomial
import FiniteHilbert.PlaneClasses

/-! Three orbit dimensions obtained directly from the monomial theorem. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Flow Finsupp Vertex

theorem mon_dimension (i j k : Fin 3) (v : Vertex) (hv : v.relation = mon i j k) :
    fiberDimension (algebra v) = ({i,j,k} : Finset (Fin 3)).card * 2 := by
  let m : Exponent 3 := single i 1 + single j 1 + single k 1
  have hm : ((homogeneousEquiv relH).symm v.relation).val = unitMon m := by
    rw [hv,mon,Terminal.product,LinearEquiv.symm_apply_apply]
    change (∏ l : Fin 3, linearForm (![basisVector i,basisVector j,basisVector k] l)) = _
    simp [Fin.prod_univ_three,unit_letter,MvPolynomial.X,unitMon,m,
      MvPolynomial.monomial_mul,add_assoc]
  rw [algebra,one_relation relShape _ m hm]
  change m.support.card * 2 = _
  simp [m,support_sum,Finsupp.support_single_ne_zero,Finset.union_assoc]
  rfl

theorem dim_pure : fiberDimension (algebra .pure) = 2 := by
  rw [mon_dimension 2 2 2 _ rfl]
  decide

theorem dim_double : fiberDimension (algebra .double) = 4 := by
  rw [mon_dimension 0 0 2 _ rfl]
  decide

theorem dim_triangle : fiberDimension (algebra .triangle) = 6 := by
  rw [mon_dimension 0 1 2 _ rfl]
  decide

end FiniteHilbert.TernaryCubic
