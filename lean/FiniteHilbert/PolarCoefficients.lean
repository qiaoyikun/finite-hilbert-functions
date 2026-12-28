import FiniteHilbert.QuadraticPairing

/-! The unordered monomial convention for quadratic polar duality. -/
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n : ℕ}

def weight (p : Sym2 (Fin n)) : ℤ := if p.IsDiag then 1 else 2

theorem weight_ne (p : Sym2 (Fin n)) : (weight p : ℂ) ≠ 0 := by
  unfold weight
  split <;> norm_num

theorem polar_product (z : Space n) (x y : Vec n) :
    2 * polar n z (mul n x y) = quad n z (x+y) - quad n z x - quad n z y := by
  rw [← polar_square,← polar_square,← polar_square]
  simp only [map_add,LinearMap.add_apply,mul_symm y x]
  ring

theorem polar_weight_basis (p q : Sym2 (Fin n)) :
    (weight p : ℂ) * polar n (basis n q) (basis n p) = (basis n q) p := by
  refine Sym2.inductionOn p fun i j ↦ ?_
  refine Sym2.inductionOn q fun k l ↦ ?_
  rw [← mul_basis i j]
  by_cases he : i = j
  · subst j
    rw [polar_square,quad_basis]
    by_cases h : i = k <;> by_cases h' : i = l <;>
      simp [weight,basis,basisVector,Pi.single_apply,Sym2.eq_iff,eq_comm,h,h']
  rw [show weight s(i,j) = 2 by simp [weight,he],Int.cast_ofNat,polar_product,
    quad_basis,quad_basis,quad_basis]
  simp only [Pi.add_apply,basis,Pi.basisFun_apply,basisVector,Pi.single_apply,Sym2.eq_iff]
  split_ifs <;> first | ring1 | (exfalso; simp_all [eq_comm])

theorem polar_weight (z : Space n) (p : Sym2 (Fin n)) :
    (weight p : ℂ) * polar n z (basis n p) = z p := by
  have h : (weight p : ℂ) • polar n (basis n p) = LinearMap.proj p := by
    apply (basis n).ext
    intro q
    rw [LinearMap.smul_apply,smul_eq_mul,polar_symm,polar_weight_basis]
    rfl
  rw [polar_symm]
  exact DFunLike.congr_fun h z

end FiniteHilbert.SymSq
