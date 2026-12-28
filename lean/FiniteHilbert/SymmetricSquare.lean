import HilbertModality.QuadraticRank
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Symmetric products and their quadratic forms

We take the unordered pairs used in the companion as a basis of the symmetric
square. The resulting covariant square of a change of basis pulls quadratic
forms back along its transpose.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

abbrev Space (n : ℕ) := Sym2 (Fin n) → ℂ
abbrev Product (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] V

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def basis (n : ℕ) := Pi.basisFun ℂ (Sym2 (Fin n))

theorem dim (n : ℕ) : finrank ℂ (Space n) = monomialCount n 2 := by
  simp [Space, Quad.card_sym]

def mul (n : ℕ) : Product n (Space n) :=
  let B := Pi.basisFun ℂ (Fin n)
  B.constr ℂ (fun i ↦ B.constr ℂ (fun j ↦ basis n s(i,j)))

theorem bv (i : Fin n) : basisVector i = Pi.basisFun ℂ (Fin n) i :=
  (Pi.basisFun_apply _ _ _).symm

theorem mul_basis (i j : Fin n) :
    mul n (basisVector i) (basisVector j) = basis n s(i,j) := by
  rw [bv, bv]
  simp only [mul, Basis.constr_basis]

theorem product_ext {A B : Product n V}
    (h : ∀ i j, A (basisVector i) (basisVector j) = B (basisVector i) (basisVector j)) :
    A = B :=
  (Pi.basisFun ℂ (Fin n)).ext fun i ↦ (Pi.basisFun ℂ (Fin n)).ext fun j ↦ by
    simpa only [bv] using h i j

theorem mul_symm (u v : Vec n) : mul n u v = mul n v u := by
  have h : mul n = (mul n).flip := by
    apply product_ext
    intro i j
    rw [LinearMap.flip_apply, mul_basis, mul_basis, Sym2.eq_swap]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

/-- Factor a symmetric multiplication through the symmetric square. -/
def lift (A : Product n V) (h : ∀ x y, A x y = A y x) : Space n →ₗ[ℂ] V :=
  (basis n).constr ℂ (Sym2.lift ⟨fun i j ↦ A (basisVector i) (basisVector j),
    fun _ _ ↦ h _ _⟩)

theorem lift_mul (A : Product n V) (h : ∀ x y, A x y = A y x) (x y : Vec n) :
    lift A h (mul n x y) = A x y := by
  have he : (mul n).compr₂ (lift A h) = A := by
    apply product_ext
    intro i j
    rw [LinearMap.compr₂_apply, mul_basis, lift, Basis.constr_basis, Sym2.lift_mk]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem hom_ext {A B : Space n →ₗ[ℂ] V}
    (h : ∀ x y, A (mul n x y) = B (mul n x y)) : A = B := by
  apply (basis n).ext
  intro a
  refine Sym2.inductionOn a fun i j ↦ ?_
  rw [← mul_basis]
  exact h _ _

def symMap (g : Vec n →ₗ[ℂ] Vec n) : Space n →ₗ[ℂ] Space n :=
  lift ((mul n).compl₁₂ g g) fun _ _ ↦ mul_symm _ _

theorem symMap_mul (g : Vec n →ₗ[ℂ] Vec n) (x y : Vec n) :
    symMap g (mul n x y) = mul n (g x) (g y) := lift_mul _ _ _ _

theorem symMap_inv (g : Vec n ≃ₗ[ℂ] Vec n) :
    (symMap g.symm.toLinearMap).comp (symMap g.toLinearMap) = LinearMap.id := by
  apply hom_ext
  intro x y
  simp only [LinearMap.comp_apply, symMap_mul, LinearEquiv.coe_coe, g.symm_apply_apply,
    LinearMap.id_apply]

def act (g : Vec n ≃ₗ[ℂ] Vec n) : Space n ≃ₗ[ℂ] Space n :=
  LinearEquiv.ofLinear (symMap g.toLinearMap) (symMap g.symm.toLinearMap)
    (symMap_inv g.symm) (symMap_inv g)

theorem act_mul (g : Vec n ≃ₗ[ℂ] Vec n) (x y : Vec n) :
    act g (mul n x y) = mul n (g x) (g y) := symMap_mul _ _ _

def dual (n : ℕ) := (Pi.basisFun ℂ (Fin n)).toDualEquiv

theorem dual_basis (i : Fin n) (x : Vec n) : dual n (basisVector i) x = x i := by
  rw [bv]
  simp only [dual, Basis.toDualEquiv_apply, Basis.toDual_apply_right, Pi.basisFun_repr]

theorem dual_symm (x y : Vec n) : dual n x y = dual n y x := by
  have h : (dual n).toLinearMap = (dual n).toLinearMap.flip := by
    apply product_ext
    intro i j
    simp only [LinearMap.flip_apply, LinearEquiv.coe_coe, dual_basis]
    simp [basisVector, Pi.single_apply, eq_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

def transpose (g : Vec n ≃ₗ[ℂ] Vec n) : Vec n ≃ₗ[ℂ] Vec n :=
  ((dual n).trans g.dualMap).trans (dual n).symm

theorem dual_transpose (g : Vec n ≃ₗ[ℂ] Vec n) (x y : Vec n) :
    dual n (transpose g x) y = dual n x (g y) := by
  simp only [transpose, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]

theorem transpose_transpose (g : Vec n ≃ₗ[ℂ] Vec n) : transpose (transpose g) = g := by
  apply LinearEquiv.ext
  intro x
  apply (dual n).injective
  apply LinearMap.ext
  intro y
  rw [dual_transpose, dual_symm x, dual_transpose, dual_symm y]

end FiniteHilbert.SymSq
