import FiniteHilbert.CubicWordTables
import FiniteHilbert.EliminateEntry
import FiniteHilbert.RationalRowZ
import FiniteHilbert.PlaneComparison

/-! Integral multiplication from one ternary cubic relation. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.TernaryCubic.Input

open IntegralTable
variable {c : Data ℚ} {a : Classes relH}

/-- The selected monomial is eliminated. The other nine positions
follow ordinary monomial order with that single position skipped. -/
def relationTable (c : Data ℚ) (p : Fin 10) : IntegralTable :=
  table (q := 9) (removeAt (clear c) p)

theorem projection_equation {R : Type} [CommRing R] [Algebra ℂ R]
    (π : Trunc relH →ₐ[ℂ] R) (c : Data ℚ) :
    π (equation c).val =
      ∑ i, (c i : ℂ) • cubes (fun j ↦ π (truncVar relH j)) i := by
  simp only [equation,make,Submodule.coe_add,Submodule.coe_smul,mon_val,map_add,map_smul,
    map_mul,ExactRank.extend]
  simp [Fin.sum_univ_succ,cubes,add_assoc]

theorem relation_zero (hz : equation c ≠ 0)
    (Q : QuotientMap (relShape.line hz) a.out.val) :
    ∑ i, (clear c i : ℂ) • cubes (fun j ↦ Q.π (truncVar relH j)) i = 0 := by
  have hh : Q.π (equation c).val = 0 := by
    rw [Q.kernel]
    change equation c ∈ plane (relShape.line hz)
    rw [relShape.plane_line]
    exact Submodule.subset_span rfl
  rw [projection_equation] at hh
  simp only [clear_cast,mul_smul,← Finset.smul_sum,hh,smul_zero]

theorem relation_correct {p : Fin 10} (hp : c p ≠ 0) (hz : equation c ≠ 0) :
    (relationTable c p).Represents (relShape.point hz) := by
  obtain ⟨Q⟩ := quotient_point (b := relShape.line hz) (a := relShape.point hz) rfl
  let x := fun i : Fin 3 ↦ Q.π (truncVar relH i)
  apply table_correct (q := 9) Q _ (others (clear c) p (cubes x)) _
    (eval_removeAt _ _ _ (clear_ne hp) (relation_zero hz Q))
  intro i
  rw [others,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (cube_mem Q.in_radical _)

end FiniteHilbert.TernaryCubic.Input
