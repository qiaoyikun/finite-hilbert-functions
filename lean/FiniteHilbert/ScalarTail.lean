import FiniteHilbert.Polarization
import FiniteHilbert.Intrinsic
import HilbertModality.ScalarLayer
import HilbertModality.LawToIdeal

noncomputable section
open HilbertModality
namespace FiniteHilbert.ScalarTail

/-!
# One-dimensional layers and all mixed products

Only the rank in degree d and the last nonzero degree e are specified.
No conditions on the earlier layers or on the number of generators are used.
-/

open HilbertModality.Binary.Scalar

variable {A : LocalModel} {d e : ℕ} {x y : A.carrier}

/-- A pure power can be chosen at the last degree, irrespective of
the dimension of that layer. -/
theorem exists_top (h : maximal A ^ e ≠ ⊥) :
    ∃ x ∈ maximal A, x^e ≠ 0 := by
  by_contra! hh
  exact h (eq_bot_iff.mpr ((power_le_iff ℂ).mpr
    (fun x hx ↦ Ideal.mem_bot.mpr (hh x hx))))

theorem lower_nonzero (hx : x ∈ maximal A) (he : x^e ≠ 0)
    (hn : maximal A ^ (e+1) = ⊥) (hd : d ≤ e) :
    x^d ∉ maximal A ^ (d+1) := by
  intro h
  have hv := Ideal.mul_mem_mul h (Ideal.pow_mem_pow hx (e-d))
  rw [← pow_add,← pow_add,show d+1+(e-d) = e+1 by omega,
    show d+(e-d) = e by omega,hn] at hv
  exact he (Ideal.mem_bot.mp hv)

def transverse (A : LocalModel) (x : A.carrier) (d : ℕ) : Ideal A.carrier :=
  PrincipalLayer.transverse x d

theorem mem_transverse : y ∈ transverse A x d ↔ y ∈ maximal A ∧ x^(d-1)*y = 0 := Iff.rfl

structure Chain (A : LocalModel) (x : A.carrier) (d e : ℕ) : Prop where
  pos : 1 ≤ d
  bound : d ≤ e
  mem : x ∈ maximal A
  nonzero : x^e ≠ 0
  cutoff : maximal A ^ (e+1) = ⊥
  powers : ∀ i, d ≤ i → maximal A ^ i = Ideal.span {x^i}

theorem chain_of_power (hd : 1 ≤ d) (hde : d ≤ e) (hr : layerRank A d = 1)
    (he : maximal A ^ e ≠ ⊥) (hn : maximal A ^ (e+1) = ⊥)
    (hx : x ∈ maximal A) (hp : x^d ∉ maximal A ^ (d+1)) : Chain A x d e := by
  cases d with
  | zero => omega
  | succ q =>
    have hs := principal_powers hx (principal hx hn hr hp)
    refine ⟨hd,hde,hx,?_,hn,hs⟩
    rw [hs _ hde] at he
    exact mt Ideal.span_singleton_eq_bot.mpr he

theorem exists_chain (hd : 1 ≤ d) (hde : d ≤ e) (hr : layerRank A d = 1)
    (he : maximal A ^ e ≠ ⊥) (hn : maximal A ^ (e+1) = ⊥) :
    ∃ x, Chain A x d e := by
  obtain ⟨x,hx,hp⟩ := exists_top he
  exact ⟨x,chain_of_power hd hde hr he hn hx (lower_nonzero hx hp hn hde)⟩

namespace Chain
variable (h : Chain A x d e)
include h

theorem generator : PrincipalLayer.Generator x d := by
  refine ⟨h.pos,h.mem,?_,h.powers⟩
  intro hz
  exact lower_nonzero h.mem h.nonzero h.cutoff h.bound (by rw [hz]; exact zero_mem _)

theorem power_ne {i : ℕ} (hi : i ≤ e) : maximal A ^ i ≠ ⊥ := by
  intro he
  exact h.nonzero (Ideal.mem_bot.mp (he ▸
    (Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow h.mem e))))

theorem decompose : maximal A = Ideal.span {x} ⊔ transverse A x d :=
  h.generator.decompose

theorem kills {u z : A.carrier} (hu : u ∈ transverse A x d)
    (hz : z ∈ maximal A ^ d) : u*z = 0 :=
  h.generator.kills hu hz

theorem annihilate : transverse A x d * maximal A ^ d = ⊥ :=
  h.generator.annihilate

theorem mixed_le : transverse A x d * maximal A ^ (d-1) ≤ maximal A ^ e :=
  h.generator.mixed_le (h.power_ne le_rfl)

theorem mixed {u z : A.carrier} (hu : u ∈ transverse A x d)
    (hz : z ∈ maximal A ^ (d-1)) : u*z ∈ maximal A ^ e :=
  h.mixed_le (Ideal.mul_mem_mul hu hz)

theorem scalar {i : ℕ} (hi : d ≤ i) (hy : y ∈ maximal A ^ i) :
    ∃ c : ℂ, y - c • x^i ∈ maximal A ^ (i+1) := by
  rw [h.powers i hi] at hy
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  refine ⟨c,?_⟩
  rw [Algebra.smul_def,mul_comm (algebraMap ℂ _ _),← mul_sub,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem _) hc

theorem last_line (hy : y ∈ maximal A ^ e) : ∃ c : ℂ, y = c • x^e := by
  obtain ⟨c,hc⟩ := h.scalar h.bound hy
  rw [h.cutoff,Ideal.mem_bot,sub_eq_zero] at hc
  exact ⟨c,hc⟩

theorem rank_one {i : ℕ} (hi : d ≤ i) (ht : i ≤ e) : layerRank A i = 1 := by
  let V := powerSpace A i
  let W := (powerSpace A (i+1)).comap V.subtype
  let v : V := ⟨x^i,Ideal.pow_mem_pow h.mem i⟩
  have hv : W.mkQ v ≠ 0 := fun hh ↦ lower_nonzero h.mem h.nonzero h.cutoff ht
    ((Submodule.Quotient.mk_eq_zero W).mp hh)
  apply (finrank_eq_one_iff_of_nonzero' (W.mkQ v) hv).mpr
  intro w
  obtain ⟨u,rfl⟩ := W.mkQ_surjective w
  obtain ⟨c,hc⟩ := h.scalar hi (y := u.val) u.property
  refine ⟨c,?_⟩
  rw [← map_smul]
  exact ((Submodule.Quotient.eq W).mpr (show u - c • v ∈ W from hc)).symm

theorem kill_tip (hy : y ∈ transverse A x d ⊔ maximal A ^ 2) :
    x^(e-1)*y = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  have h1 : x^(e-1)*u = 0 := by
    have := h.bound
    rw [show e-1 = e-d+(d-1) by have := h.pos; omega,pow_add,mul_assoc,
      (mem_transverse.mp hu).2,mul_zero]
  have h2 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h.mem (e-1)) hv
  rw [← pow_add,show e-1+2 = e+1 by have := h.pos;have := h.bound;omega,
    h.cutoff,Ideal.mem_bot] at h2
  rw [mul_add,h1,h2,zero_add]

theorem tangent (hy : y ∈ maximal A) :
    ∃ c : ℂ, y - c • x ∈ transverse A x d ⊔ maximal A ^ 2 := by
  rw [h.decompose] at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c,hc⟩ := A.sub_scalar_mem a
  exact ⟨c,Submodule.mem_sup.mpr
    ⟨v,hv,x*(a-algebraMap ℂ _ c),by rw [sq]; exact Ideal.mul_mem_mul h.mem hc,by rw [Algebra.smul_def]; ring⟩⟩

/-- On the tangent space the covector is defined by multiplying by x^(e-1).
Its kernel is the image of the transverse ideal. -/
theorem covector : ∃ L : A.carrier →ₗ[ℂ] ℂ, L x = 1 ∧
    (∀ y ∈ maximal A, x^(e-1)*y = L y • x^e) ∧
    (∀ y ∈ maximal A, y - L y • x ∈ transverse A x d ⊔ maximal A ^ 2) ∧
    ∀ y ∈ maximal A, L y = 0 ↔ y ∈ transverse A x d ⊔ maximal A ^ 2 := by
  have hx : x^e ∉ (⊥ : Submodule ℂ A.carrier) := h.nonzero
  obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem hx
  let L := (g (x^e))⁻¹ • g.comp (LinearMap.mul ℂ A.carrier (x^(e-1)))
  have he : x^(e-1)*x = x^e := by
    have := h.pos.trans h.bound
    rw [← pow_succ,Nat.sub_add_cancel this]
  have hc (y : A.carrier) (c : ℂ) (hy : y - c • x ∈ transverse A x d ⊔ maximal A ^ 2) :
      x^(e-1)*y = c • x^e ∧ L y = c := by
    have hz := h.kill_tip hy
    rw [mul_sub,mul_smul_comm,he,sub_eq_zero] at hz
    refine ⟨hz,?_⟩
    change (g (x^e))⁻¹ * g (x^(e-1)*y) = c
    rw [hz,map_smul,smul_eq_mul,mul_comm c,inv_mul_cancel_left₀ hg]
  have hd (y) (hy : y ∈ maximal A) : y - L y • x ∈ transverse A x d ⊔ maximal A ^ 2 := by
    obtain ⟨c,hc'⟩ := h.tangent hy
    rwa [(hc y c hc').2]
  refine ⟨L,(hc x 1 (by simp)).2,fun y hy ↦ (hc y _ (hd y hy)).1,hd,?_⟩
  intro y hy
  constructor
  · intro hh
    simpa [hh] using hd y hy
  exact fun hh ↦ (hc y 0 (by simpa using hh)).2

end Chain

end FiniteHilbert.ScalarTail
