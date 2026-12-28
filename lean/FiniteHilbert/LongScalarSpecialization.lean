import FiniteHilbert.LongScalarComparison
import FiniteHilbert.LongScalarDenominators
import FiniteHilbert.LongScalarNormalized
import FiniteHilbert.LongScalarCriterion

/-! A specialization of algebras induces a limit of normalized affine transforms. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {m : ℕ} {A : LocalModel} {t : Coeff} {B : Frame e d m} {β γ : Law m}

open Polynomial

theorem law_test (hd : 2 ≤ d) (hl : d < e) {p q : ℂ[X]}
    (hp : p.natDegree ≤ d-2) (hq : q.natDegree ≤ d-2) (hn : q.eval 0 ≠ 0)
    (h : atPolynomial hd hl.le q ≤ atPolynomial hd hl.le p)
    (f : MvPolynomial ℂ ℂ)
    (hs : ∀ a b : ℂ, b ≠ 0 → p.eval a ≠ 0 →
      MvPolynomial.eval (fun z ↦ p.eval (a+b*z) / p.eval a) f = 0) :
    MvPolynomial.eval (normalize q) f = 0 := by
  let B := frame hd hl.le
  let s := decode (d-2) p
  let t := decode (d-2) q
  let U := law B (rows s)
  let V := law B (rows t)
  have he : Degenerates U V := (ofLaw_le_iff (model hd hl.le s) (model hd hl.le t)).mp h
  obtain ⟨i,hi⟩ : ∃ i, P B e i ≠ 0 := by
    by_contra! h0
    exact P_ne B (by omega) (funext h0)
  obtain ⟨F,hF,ht,hu⟩ := ScalarTail.lift B (rows s) (rows t) hd hl.le
  obtain ⟨R⟩ := has_reader hd hl.le s
  obtain ⟨T⟩ := has_reader hd hl.le t
  let D := fun β ↦ PowerTest (P B 1) (e-1) β i
  let G := fun β z ↦ observe β (P B 1) (F β) z (d-2) i
  have hv : D V ≠ 0 := by
    unfold D V
    rwa [powerTest B _ hd hl.le,Nat.sub_add_cancel (by omega)]
  have hv' (z) : G V z = q.eval z * P B e i := by
    dsimp only [G,V,B] at *
    rw [ht,T.calibrated hd hl.le,Pi.smul_apply,smul_eq_mul,show encode (d-2) t = q from
      encode_decode hq]
  have h0 : G V 0 ≠ 0 := (hv' 0).symm ▸ mul_ne_zero hn hi
  have eq : normalize q = fun z ↦ G V z / G V 0 := by
    ext z
    rw [normalize,hv',hv',mul_div_mul_right _ _ hi]
  rw [eq]
  refine local_test (F := G) (D := D) he (poly_powerTest _ _ _)
    (fun z ↦ observe_poly _ hF z _ i) hv h0 f ?_
  rintro β ⟨g,hg⟩ hD hG
  obtain ⟨y,hy,hf⟩ := hu β g hg
  obtain ⟨w,τ,c,hw⟩ := observed_orbit R hd hl (P B 1) y hy g hg i hD
  have hg' (z) : G β z = c*w^2*p.eval (τ+w*z) := by
    unfold G
    rw [← hf,hw,show encode (d-2) s = p from encode_decode hp]
  rw [hg',mul_zero,add_zero] at hG
  have hb : w ≠ 0 := by intro h; simp [h] at hG
  have hh : (fun z ↦ G β z / G β 0) = fun z ↦ p.eval (τ+w*z)/p.eval τ := by
    ext z
    rw [hg',hg',mul_zero,add_zero,mul_div_mul_left _ _ (left_ne_zero_of_mul hG)]
  rw [hh]
  exact hs τ w hb (right_ne_zero_of_mul hG)

end FiniteHilbert.LongScalar
