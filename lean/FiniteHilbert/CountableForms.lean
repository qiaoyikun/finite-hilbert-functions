import FiniteHilbert.Cardinality
import FiniteHilbert.ShiftedClassification
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# At most countably many classes descend to a fixed countable ring

Encode the entire multiplication, including the unit, in any basis of
a finite free form. Equal codes give isomorphic complexifications. No
assumption on uniqueness of the form, or locality over the smaller
ring, is needed.
-/

open HilbertModality Module TensorProduct Cardinal
namespace FiniteHilbert.Descent

variable {H : HF} {a b : Classes H}

/-- Finite free descent along the specified algebra structure on the complex numbers. -/
def HasForm (K : Type) [CommRing K] [Algebra K ℂ] (a : Classes H) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (n : ℕ),
    Nonempty (Basis (Fin n) K R) ∧ Nonempty (ℂ ⊗[K] R ≃ₐ[ℂ] a.out.val.carrier)

abbrev ArrayOf (K : Type) := Σ n : ℕ, Fin n → Fin n → Fin n → K

variable {K : Type} [CommRing K] [Algebra K ℂ] {t : ArrayOf K}

def Recorded (a : Classes H) (t : ArrayOf K) : Prop :=
  ∃ B : Basis (Fin t.1) ℂ a.out.val.carrier, ∀ i j,
    B i * B j = ∑ k, algebraMap K ℂ (t.2 i j k) • B k

theorem HasForm.record (h : HasForm K a) : ∃ t : ArrayOf K, Recorded a t := by
  obtain ⟨R,_,_,n,⟨B⟩,⟨f⟩⟩ := h
  let C := B.baseChange ℂ
  refine ⟨⟨n,fun i j k ↦ B.repr (B i * B j) k⟩,C.map f.toLinearEquiv,?_⟩
  intro i j
  have he (k : Fin n) (z : K) :
      (1 : ℂ) ⊗ₜ[K] (z • B k) = algebraMap K ℂ z • C k := by
    rw [← TensorProduct.smul_tmul z (1 : ℂ) (B k), ← Algebra.algebraMap_eq_smul_one]
    simp only [C, Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hm : C i * C j = ∑ k, algebraMap K ℂ (B.repr (B i * B j) k) • C k := by
    rw [show C i = (1 : ℂ) ⊗ₜ[K] B i from B.baseChange_apply _ _,
      show C j = (1 : ℂ) ⊗ₜ[K] B j from B.baseChange_apply _ _,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp_rw [← he]
    rw [← TensorProduct.tmul_sum, Basis.sum_repr]
  simpa only [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, map_mul, map_sum,
    map_smul] using congrArg f hm

private theorem mul_ext {U V : Type} [CommRing U] [CommRing V] [Algebra ℂ U] [Algebra ℂ V]
    {ι : Type} (B : Basis ι ℂ U) (f : U ≃ₗ[ℂ] V)
    (h : ∀ i j, f (B i * B j) = f (B i) * f (B j)) :
    ∀ x y, f (x*y) = f x * f y := by
  have step (x : U) (hx : ∀ j, f (x * B j) = f x * f (B j)) :
      ∀ y, f (x*y) = f x * f y := by
    have he : f.toLinearMap.comp (LinearMap.mul ℂ U x) =
        (LinearMap.mul ℂ V (f x)).comp f.toLinearMap := B.ext hx
    exact fun y ↦ LinearMap.congr_fun he y
  exact fun x ↦ step x fun j ↦ by rw [mul_comm x, step (B j) (h j), mul_comm]

theorem Recorded.unique (ha : Recorded a t) (hb : Recorded b t) : a = b := by
  obtain ⟨B,hB⟩ := ha
  obtain ⟨C,hC⟩ := hb
  let f := B.equiv C (Equiv.refl _)
  have hf : ∀ x y, f (x*y) = f x * f y := by
    apply mul_ext B
    intro i j
    rw [hB]
    simp only [f, map_sum, map_smul, Basis.equiv_apply, Equiv.refl_apply, hC]
  have hu : f 1 = 1 := by
    obtain ⟨x,hx⟩ := f.surjective 1
    simpa only [one_mul,hx,mul_one] using (hf 1 x).symm
  exact Monomial.iso_class (AlgEquiv.ofLinearEquiv f hu hf)

theorem countable_forms (K : Type) [CommRing K] [Algebra K ℂ] [Countable K] (H : HF) :
    Countable {a : Classes H // HasForm K a} := by
  let c := fun a : {a : Classes H // HasForm K a} ↦ a.property.record.choose
  have hc : Function.Injective c := by
    intro x y he
    have hx : Recorded x.val (c x) := x.property.record.choose_spec
    rw [he] at hx
    exact Subtype.ext (hx.unique y.property.record.choose_spec)
  exact hc.countable

end FiniteHilbert.Descent
