import FiniteHilbert.OneLayer
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The common tangent functional without a coefficient field

Choose x at a nonterminal principal power. For y in the maximal
ideal, the equation x^(d-1)y = a x^d determines a modulo that ideal.
Taking this residue gives the common functional on the tangent space.
-/

noncomputable section
open IsLocalRing
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {x : R} {d i : ℕ}

structure Generator (x : R) (d : ℕ) : Prop where
  pos : 1 ≤ d
  mem : x ∈ maximalIdeal R
  nonzero : x^d ≠ 0
  powers : ∀ i, d ≤ i → maximalIdeal R ^ i = Ideal.span {x^i}

theorem exists_generator (hd : 1 ≤ d) (hp : (maximalIdeal R ^ d).IsPrincipal)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ x : R, Generator x d := by
  obtain ⟨x,hx,he⟩ := local_generator hd hp hn
  refine ⟨x,hd,hx,?_,he⟩
  intro hh
  apply hn
  rw [he (d+1) (by omega),pow_succ,hh,zero_mul,Ideal.span_singleton_eq_bot]

def transverse (x : R) (d : ℕ) : Ideal R :=
  maximalIdeal R ⊓ LinearMap.ker (LinearMap.mul R R (x^(d-1)))

theorem transverse_iff {y : R} :
    y ∈ transverse x d ↔ y ∈ maximalIdeal R ∧ x^(d-1)*y = 0 := Iff.rfl

namespace Generator

variable (h : Generator x d)
include h

theorem power_ne {j : ℕ} (hj : d ≤ j) (hn : maximalIdeal R ^ j ≠ ⊥) :
    x^j ≠ 0 := by
  rw [h.powers j hj] at hn
  exact mt Ideal.span_singleton_eq_bot.mpr hn

theorem coefficient (y : maximalIdeal R) : ∃ a, a*x^d = x^(d-1)*y.val := by
  apply Ideal.mem_span_singleton'.mp
  rw [← h.powers d le_rfl]
  have hy := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem (d-1)) y.property
  rwa [← pow_succ,Nat.sub_add_cancel h.pos] at hy

theorem residue_unique {a b : R} (he : a*x^d = b*x^d) : residue R a = residue R b := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  by_contra hn
  apply h.nonzero
  apply (notMem_maximalIdeal.mp hn).mul_right_eq_zero.mp
  rw [sub_mul,he,sub_self]

def lift (y : maximalIdeal R) : R := (h.coefficient y).choose

theorem lift_spec (y : maximalIdeal R) : h.lift y * x^d = x^(d-1)*y.val :=
  (h.coefficient y).choose_spec

/-- A linear map over the ring, with values in its residue field. -/
def functional : maximalIdeal R →ₗ[R] ResidueField R where
  toFun y := residue R (h.lift y)
  map_add' a b := by
    rw [← map_add]
    apply h.residue_unique
    rw [add_mul,h.lift_spec,h.lift_spec,h.lift_spec,Submodule.coe_add,mul_add]
  map_smul' a y := by
    change residue R _ = residue R a * residue R (h.lift y)
    rw [← map_mul]
    apply h.residue_unique
    rw [mul_assoc,h.lift_spec,h.lift_spec,Submodule.coe_smul_of_tower,smul_eq_mul,mul_left_comm]

theorem evaluates (y : maximalIdeal R) {a : R} (he : a*x^d = x^(d-1)*y.val) :
    h.functional y = residue R a :=
  h.residue_unique ((h.lift_spec y).trans he.symm)

theorem normalized : h.functional ⟨x,h.mem⟩ = 1 := by
  rw [← map_one (residue R)]
  apply h.evaluates
  change 1*x^d = x^(d-1)*x
  rw [one_mul,← pow_succ,Nat.sub_add_cancel h.pos]

theorem square_zero (y : maximalIdeal R) (hy : y.val ∈ maximalIdeal R ^ 2) :
    h.functional y = 0 := by
  have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem (d-1)) hy
  rw [← pow_add,show d-1+2 = d+1 by have := h.pos; omega,
    pow_succ',h.powers d le_rfl,Ideal.mem_mul_span_singleton] at hm
  obtain ⟨a,ha,he⟩ := hm
  rw [h.evaluates y he,residue_eq_zero_iff]
  exact ha

theorem difference (y : maximalIdeal R) :
    y.val - h.lift y * x ∈ transverse x d := by
  refine ⟨sub_mem y.property (Ideal.mul_mem_left _ _ h.mem),?_⟩
  change x^(d-1)*(y.val - h.lift y*x) = 0
  rw [mul_sub,← h.lift_spec y,mul_left_comm (x^(d-1)) (h.lift y),← pow_succ,
    Nat.sub_add_cancel h.pos,sub_self]

/-- The kernel is the image modulo m² of m ∩ Ann(x^(d-1)). -/
theorem kernel (y : maximalIdeal R) :
    h.functional y = 0 ↔ ∃ u ∈ maximalIdeal R,
      x^(d-1)*u = 0 ∧ y.val-u ∈ maximalIdeal R ^ 2 := by
  constructor
  · intro hy
    have hm : h.lift y ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hy
    have hv : h.lift y * x ∈ maximalIdeal R ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul hm h.mem
    have hd := transverse_iff.mp (h.difference y)
    exact ⟨_,hd.1,hd.2,by rwa [sub_sub_cancel]⟩
  rintro ⟨u,hu,hx,hm⟩
  let z : maximalIdeal R := ⟨u,hu⟩
  have hz : h.functional z = 0 := by
    rw [← map_zero (residue R)]
    exact h.evaluates z ((zero_mul _).trans hx.symm)
  have := h.square_zero (y-z) hm
  rwa [map_sub,hz,sub_zero] at this

end Generator
end FiniteHilbert.PrincipalLayer
