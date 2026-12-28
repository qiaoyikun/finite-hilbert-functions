import FiniteHilbert.SlopeCubicDegree
import FiniteHilbert.SplitPolynomial

/-! A quadratic test and a cubic test give the exact least degree of a split representative. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

theorem finite_degree (ht : t.val = some r) (hr : r ∈ k) :
    degree k t = (if SquareDelta k r then 1 else 2) * (if HasCubicRoot k r then 1 else 3) := by
  have hc := root_degree_iff ht hr
  by_cases hd : SquareDelta k r
  · rw [if_pos hd,one_mul]
    split
    · exact degree_one.mpr ((split_two ht).mpr ⟨hd,by assumption⟩)
    rename_i h
    exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (degree_three ht hr hd)).resolve_left (fun e ↦ h (hc.mpr (.inl e)))
  rw [if_neg hd]
  have he := degree_even ht hr hd
  split
  · rename_i h
    have hh := hc.mp h
    omega
  rename_i hn
  have hv := degree_six (parameter_mem ht hr)
  have hl := Nat.le_of_dvd (by decide : 0 < 6) hv
  have hu := mt hc.mpr hn
  have hp := degree_pos (parameter_mem ht hr)
  have h₄ : degree k t ≠ 4 := fun e ↦ (by decide : ¬ 4 ∣ 6) (e ▸ hv)
  omega

theorem harmonic_degree (k : Subfield ℂ) (ht : t.val = none) : degree k t = 1 :=
  degree_one.mpr (split_harmonic k ht)

theorem equi_degree (k : Subfield ℂ) (ht : t.val = some 0) :
    degree k t = if ∃ u ∈ k, u^2 = -3 then 1 else 2 := by
  have hc : HasCubicRoot k 0 := by
    refine ⟨-1/3,k.div_mem (k.neg_mem k.one_mem) ?_,by norm_num [cubic]⟩
    simpa using natCast_mem k 3
  have h₃ : (3 : ℂ) ∈ k := by simpa using natCast_mem k 3
  have he : SquareDelta k 0 ↔ ∃ u ∈ k, u^2 = -3 := by
    simp only [SquareDelta,delta,mul_zero,sub_zero]
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨u/3,k.div_mem hu h₃,by rw [div_pow,h]; norm_num⟩
    rintro ⟨u,hu,h⟩
    exact ⟨3*u,k.mul_mem h₃ hu,by rw [mul_pow,h]; norm_num⟩
  rw [finite_degree ht k.zero_mem,if_pos hc,mul_one]
  simp only [he]

end FiniteHilbert.Segre.Four.Chart
