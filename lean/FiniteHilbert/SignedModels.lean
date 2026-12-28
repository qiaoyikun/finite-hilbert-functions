import FiniteHilbert.CubicRelations
import FiniteHilbert.SignedTable
import FiniteHilbert.ScalarModels

/-!
# A monomial basis for a presented algebra
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

def realize (A : LocalModel) (x y : A.carrier) : Vec 7 →ₗ[ℂ] A.carrier :=
  B.constr ℂ fun i ↦ x^(xp i)*y^(yp i)

theorem evaluate (i : Fin 7) :
    realize A x y (B i) = x^(xp i)*y^(yp i) := Basis.constr_basis _ _ _ _

theorem Presented.realize_word (h : Presented A x y p) (ha : HasHilbert A H)
    (i j : ℕ) (hi : 0 < i+j) : realize A x y (word p i j) = x^i*y^j := by
  by_cases h3 : 3 < i+j
  · have hz := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left i)
      (Ideal.pow_mem_pow h.gen.right j)
    rw [← pow_add] at hz
    have ht := Ideal.pow_le_pow_right (I := maximal A) (show 4 ≤ i+j from h3) hz
    rwa [high p h3,map_zero,eq_comm,← Ideal.mem_bot,← show maximal A ^ 4 = ⊥ from ha.2.2.1]
  have hx : i ≤ 3 := by omega
  have hy : j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    (simp only [word,map_add,map_smul,evaluate]; simp [xp,yp,h.xy2,h.y3])

theorem Presented.models (h : Presented A x y p) (ha : HasHilbert A H) :
    ModelsLaw A (law p) := by
  refine Words.models_pair ha h.gen B (realize A x y) ?_ ?_ ?_ ?_
  · exact ⟨B 0,by change realize A x y (B _) = _; rw [evaluate]; simp [xp,yp]⟩
  · exact ⟨B 1,by change realize A x y (B _) = _; rw [evaluate]; simp [xp,yp]⟩
  · intro i
    change realize A x y (B i) ∈ maximal A
    rw [evaluate]
    have ht := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left (xp i))
      (Ideal.pow_mem_pow h.gen.right (yp i))
    rw [← pow_add] at ht
    exact Ideal.pow_le_self (pos i).ne' ht
  intro i j
  change realize A x y (law p (B i) (B j)) = realize A x y (B i)*realize A x y (B j)
  rw [law_basis,h.realize_word ha _ _ (by have := pos i; omega),evaluate,evaluate,pow_add,
    pow_add,mul_mul_mul_comm]

end FiniteHilbert.BinaryPencil
