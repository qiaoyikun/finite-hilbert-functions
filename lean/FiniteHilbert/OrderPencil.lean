import FiniteHilbert.OrderTransform
import FiniteHilbert.BracketWeights
import FiniteHilbert.FibreScalar

/-! Interpolate the two products in each ordered class.
Both integer parameters can be chosen to avoid a given finite set. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

open Polynomial Brackets

def Orbit.code (O : Orbit L u) (n : ℕ) (t : ↥O.keys) := Codes.linear n t.val

theorem Orbit.separating (O : Orbit L u) : ∃ n, Function.Injective (O.code n) := by
  obtain ⟨n,hn⟩ := Codes.some_linear O.keys.finite_toSet
  exact ⟨n,fun t s he ↦ Subtype.ext (hn t.property s.property he)⟩

theorem Orbit.code_map (O : Orbit L u) (hs : Fixes L ∅ σ) (n : ℕ) (t : ↥O.keys) :
    σ (O.code n t) = O.code n (O.perm hs t) :=
  (Codes.linear_map _ _ _).symm

variable (O : Orbit L u) (h : Family L u B) (e f : Layout B q r)

def mix (a : ℕ) (t : Index d → ℂ) (z : Option ℂ) :=
  product h e t z + a * product h f t z

def pencil (n a : ℕ) (z : Option ℂ) :=
  Brackets.combine (O.code n) fun t : ↥O.keys ↦ mix h e f a t.val z

def value (n a b : ℕ) (z : Option ℂ) := (pencil O h e f n a z).eval (b : ℂ)

def equation (n a b : ℕ) : ℂ[X] :=
  ∑ t : ↥O.keys, C ((kernel (O.code n) t).eval (b : ℂ)) *
    (productPoly h e t.val + C (a : ℂ) * productPoly h f t.val)

theorem equation_reads (n a b : ℕ) :
    ReadsAt (size u*q) (value O h e f n a b) (equation O h e f n a b) := by
  have he : value O h e f n a b =
      fun z ↦ ∑ t : ↥O.keys, (kernel (O.code n) t).eval (b : ℂ) * mix h e f a t.val z := by
    funext z
    rw [value,pencil,combine_eval]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [he,equation]
  apply ReadsAt.sum (a := fun t z ↦ (kernel (O.code n) t).eval (b : ℂ) * mix h e f a t.val z)
  intro t _
  obtain ⟨v,hv⟩ := O.occurs _ t.property
  exact ((product_reads h e hv).add ((product_reads h f hv).scale _)).scale _

theorem value_map (M : Change u σ) (hs : Fixes L ∅ σ) (n a b : ℕ) (x : ℂ) :
    σ (value O h e f n a b (some x)) =
      (multiplier M h q r x)⁻¹ * value O h e f n a b (M.target x) := by
  apply combine_map σ (O.perm hs) (O.code_map hs n)
  intro t
  change σ (mix h e f a t.val (some x)) = _ * mix h e f a (σ ∘ t.val) _
  rw [mix,mix,map_add,map_mul,map_natCast,product_map M O,product_map M O]
  rw [mul_left_comm (a : ℂ),← mul_add,inv_mul_cancel_left₀ (multiplier_ne M h q r x)]

variable {e f}

theorem mix_avoid (ha : Apart e f) (S : Finset (Option ℂ)) :
    ∃ a : ℕ, ∀ z ∈ S, mix h e f a (invariant u) z ≠ 0 := by
  let P (z : ↥S) := C (product h e (invariant u) z) +
    C (product h f (invariant u) z) * Polynomial.X
  have hp (z : ↥S) : P z ≠ 0 := by
    intro he
    rcases products_apart h ha z.val with h'|h'
    · apply h'
      simpa [P] using congrArg (eval (0 : ℂ)) he
    apply h'
    simpa [P,coeff_C_mul] using congrArg (fun p : ℂ[X] ↦ p.coeff 1) he
  obtain ⟨a,havoid⟩ := natural_avoid P hp
  refine ⟨a,fun z hz ↦ ?_⟩
  have hn := havoid ⟨z,hz⟩
  simpa only [P,eval_add,eval_C,eval_mul,eval_X,mix,mul_comm (a : ℂ)] using hn

theorem value_avoid (ha : Apart e f) (S : Finset (Option ℂ)) :
    ∃ n a b : ℕ, ∀ z ∈ S, value O h e f n a b z ≠ 0 := by
  obtain ⟨a,ha⟩ := mix_avoid h ha S
  obtain ⟨n,hn⟩ := O.separating
  have hp (z : ↥S) : pencil O h e f n a z ≠ 0 := by
    intro he
    have hz := congrArg (eval (O.code n O.base)) he
    rw [pencil,combine_at,eval_zero] at hz
    exact mul_ne_zero (ha _ z.property) (kernel_at hn O.base) hz
  obtain ⟨b,hb⟩ := natural_avoid _ hp
  exact ⟨n,a,b,fun z hz ↦ hb ⟨z,hz⟩⟩

end FiniteHilbert.BinaryForms.Ordered
