import FiniteHilbert.LongScalarProbe
import FiniteHilbert.LongScalarAffine

/-! Reading products of vectors inside one local algebra. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {m : ℕ} {A : LocalModel} {t : Coeff} {B : Frame e d m} {β γ : Law m}

structure Reader (B : Frame e d m) (t : Coeff) where
  A : LocalModel
  profile : HasHilbert A (hilbert d e)
  f : Vec m →ₗ[ℂ] A.carrier
  inj : Function.Injective f
  range : LinearMap.range f = powerSpace A 1
  mul : ∀ a b, f (law B (rows t) a b) = f a * f b

theorem has_reader (hd : 2 ≤ d) (he : d ≤ e) (t : Coeff) :
    Nonempty (Reader (frame hd he) t) := by
  let a := point hd he t
  obtain ⟨x,y,h⟩ := (point_iff hd he (a := a)).mp rfl
  obtain ⟨f,hi,hr,hf⟩ := h.models (frame hd he) a.out.property hd he
  exact ⟨_,a.out.property,f,hi,hr,hf⟩

namespace Reader

variable (R : Reader B t) (hd : 2 ≤ d) (he : d ≤ e)

theorem mem (u : Vec m) : R.f u ∈ maximal R.A := by
  have hv : R.f u ∈ LinearMap.range R.f := ⟨u,rfl⟩
  rw [R.range,powerSpace,pow_one] at hv
  exact hv

include hd he in
theorem presented : Presented R.A (R.f (P B 1)) (R.f (Y B)) e d (rows t) := by
  have hp := of_coordinates B hd he (ends he R.profile).2 R.range R.mul
  rwa [W_y _ _ hd] at hp

include hd he in
theorem read_power (j : ℕ) (hj : 0 < j) : R.f (P B j) = (R.f (P B 1))^j := by
  have h := test_read R.mul (P B 1) (j-1)
  rwa [powerTest B _ hd he,Nat.sub_add_cancel hj] at h

include R hd he in
theorem calibrated (z : ℂ) :
    observe (law B (rows t)) (P B 1) (Y B) z (d-2) = (encode (d-2) t).eval z • P B e := by
  apply R.inj
  rw [observe_read R.mul,read_polynomial hd (R.presented hd he),map_smul,
    R.read_power hd he e (by omega)]

include hd he in
theorem kills {v : Vec m} (hl : d < e) (hv : v ∈ K B) : Kills R.A d (R.f v) := by
  have h := adapted_of_presented hd hl R.profile (R.presented hd he)
  have hx := annihilate B (rows t) hd he _ (powerTest_mem (P B 1) (d-1)
    (law B (rows t))) hv
  rw [LinearMap.mem_ker] at hx
  have hh := congrArg R.f hx
  rw [R.mul,map_zero,test_read R.mul,Nat.sub_add_cancel (by omega : 1 ≤ d)] at hh
  intro w hw
  rw [h.chain.powers d le_rfl,Ideal.mem_span_singleton] at hw
  obtain ⟨c,rfl⟩ := hw
  rw [← mul_assoc,mul_comm _ (_^d),hh,zero_mul]

end Reader

end FiniteHilbert.LongScalar
