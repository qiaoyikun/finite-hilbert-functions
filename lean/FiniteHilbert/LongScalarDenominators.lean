import FiniteHilbert.PolynomialTests
import HilbertModality.DenseFiber

/-! Test projective polynomial data on the open part of a law orbit. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar
open MvPolynomial

variable {m : ℕ} {β γ : Law m} {F : Law m → ℂ → ℂ} {D : Law m → ℂ}

/-- One spare factor ensures the formula is polynomial also at the zeros
of the denominator, where division in the field returns zero. -/
theorem clear_normalization (hf : ∀ z, PolyOn lawCoordinates (fun β ↦ F β z))
    (p : MvPolynomial ℂ ℂ) :
    ∃ n : ℕ, PolyOn lawCoordinates
      (fun β ↦ eval (fun z ↦ F β z / F β 0) p * (F β 0)^n) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,(PolyOn.const _ c).congr fun β ↦ ?_⟩
    rw [eval_C,pow_zero,mul_one]
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,((hm.mul ((hf 0).pow n)).add (hn.mul ((hf 0).pow m))).congr fun β ↦ ?_⟩
    rw [map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,hn⟩ := hp
    refine ⟨n+2,(hn.mul ((hf i).mul (hf 0))).congr fun β ↦ ?_⟩
    rw [map_mul,eval_X,pow_add]
    by_cases h : F β 0 = 0
    · simp [h]
    field_simp
    ring

theorem local_test (h : Degenerates β γ)
    (hd : PolyOn lawCoordinates D) (hf : ∀ z, PolyOn lawCoordinates (fun β ↦ F β z))
    (hg : D γ ≠ 0) (hn : F γ 0 ≠ 0) (p : MvPolynomial ℂ ℂ)
    (hs : ∀ b ∈ lawOrbit β, D b ≠ 0 → F b 0 ≠ 0 → eval (fun z ↦ F b z / F b 0) p = 0) :
    eval (fun z ↦ F γ z / F γ 0) p = 0 := by
  obtain ⟨n,hp⟩ := clear_normalization hf p
  have he : (eval (fun z ↦ F γ z / F γ 0) p * (F γ 0)^n) * (D γ * F γ 0) = 0 := by
    apply h.zero (hp.mul (hd.mul (hf 0)))
    intro b hb
    by_cases hd : D b = 0
    · rw [hd,zero_mul,mul_zero]
    by_cases hn : F b 0 = 0
    · rw [hn,mul_zero,mul_zero]
    rw [hs b hb hd hn,zero_mul,zero_mul]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (mul_ne_zero hg hn))).resolve_right (pow_ne_zero _ hn)

end FiniteHilbert.LongScalar
