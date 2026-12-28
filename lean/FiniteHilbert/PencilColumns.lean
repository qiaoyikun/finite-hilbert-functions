import FiniteHilbert.PolarCoefficients
import FiniteHilbert.QuadraticTableZ
import FiniteHilbert.DualClasses

/-! Clearing a common denominator in two symmetric matrices.
The coefficients of the relations of the polar algebra are weighted columns. -/
open HilbertModality Module
namespace FiniteHilbert.SymSq

abbrev Columns (n : ℕ) := Sym2 (Fin n) → Fin 2 → ℤ

namespace Columns

open IntegralTable
variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}

structure Writes (C : Columns n) (A : Projection n 2) (d : ℂ) : Prop where
  ne : d ≠ 0
  at_basis : ∀ p i, (C p i : ℂ) = d * A (basis n p) i

def output (C : Columns n) (i j : Fin n) :=
  term (C s(i,j) 0) (0 : Fin 2) ++ term (C s(i,j) 1) 1

def outputTable (C : Columns n) := tableZ C.output

theorem Writes.output_correct (h : Writes C A d) (ha : law A ∈ orbit a) :
    C.outputTable.Represents a := by
  apply tableZ_correct _ A (surj_of_orbit ha) ha (fun i ↦ d⁻¹ • basisVector i)
    (Fintype.card_fin _)
  intro i j
  rw [output,eval_append,eval_term,eval_term,h.at_basis,h.at_basis]
  funext k
  fin_cases k <;> simp [Pi.single_apply,basisVector] <;> field_simp [h.ne]

def weighted (C : Columns n) : Columns n := fun p i ↦ weight p * C p i

theorem Writes.relation (h : Writes C A d) (he : LinearMap.ker B = perp (LinearMap.ker A))
    (i : Fin 2) : ∑ p, (C.weighted p i : ℂ) • B (basis n p) = 0 := by
  let w := (polar n).symm ((LinearMap.proj i).comp A)
  have hw : polar n w = (LinearMap.proj i).comp A := (polar n).apply_symm_apply _
  have hz : B w = 0 := by
    rw [← LinearMap.mem_ker,he,mem_perp]
    intro x hx
    rw [hw,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]
  have hc (p) : (C.weighted p i : ℂ) = d * (basis n).repr w p := by
    have he' := polar_weight w p
    rw [hw] at he'
    change (weight p : ℂ) * A (basis n p) i = w p at he'
    rw [weighted,Int.cast_mul,h.at_basis,
      show (basis n).repr w p = w p from Pi.basisFun_repr _ _ _ _,← he']
    ring
  simp only [hc,mul_smul]
  rw [← Finset.smul_sum]
  simp only [← map_smul,← map_sum]
  rw [Basis.sum_repr,map_smul,hz,smul_zero]

end Columns

end FiniteHilbert.SymSq
