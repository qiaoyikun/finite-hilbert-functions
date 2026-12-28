import FiniteHilbert.LongScalarMatching

/-! A list parametrization of all nonzero classes. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (he : d ≤ e)

def origin := atPolynomial hd he 0

def algebra (u : Vec r) := atPolynomial hd he (split u)

theorem normal (hl : d < e) (a : Classes (hilbert d e)) :
    a = origin hd hl.le ∨ ∃ r ≤ d-2, ∃ u : Vec r, a = algebra hd hl.le u := by
  obtain ⟨p,hp,rfl⟩ := represented hd hl.le a
  by_cases h : p = 0
  · exact .inl (by rw [h]; rfl)
  obtain ⟨u,hu⟩ := factorize h
  refine .inr ⟨_,hp,u,Eq.symm ((atPolynomial_eq hd hl (p := split u)
    (by simpa using hp) hp).mpr ?_)⟩
  exact ⟨0,1,p.leadingCoeff,one_ne_zero,leadingCoeff_ne_zero.mpr h,
    fun z ↦ by simpa only [zero_add,one_mul,eval_mul,eval_C] using congrArg (eval z) hu⟩

theorem algebra_ne (hl : d < e) (hr : r ≤ d-2) (u : Vec r) :
    algebra hd hl.le u ≠ origin hd hl.le := by
  intro h
  obtain ⟨τ,w,c,_,hc,hf⟩ := (atPolynomial_eq hd hl (by simpa using hr)
    (by simp : (0 : ℂ[X]).natDegree ≤ d-2)).mp h
  apply split_ne u
  apply Polynomial.funext
  intro z
  simpa using (mul_eq_zero.mp ((hf z).symm.trans eval_zero)).resolve_left hc

theorem same_length (hl : d < e) (hr : r ≤ d-2) (hs : l ≤ d-2)
    (h : algebra hd hl.le u = algebra hd hl.le v) : r = l :=
  affine_split_length ((atPolynomial_eq hd hl (by simpa using hr) (by simpa using hs)).mp h)

theorem algebra_eq (hl : d < e) {u v : Vec r} (hr : r ≤ d-2) :
    algebra hd hl.le u = algebra hd hl.le v ↔
      ∃ (τ w : ℂ) (σ : Equiv.Perm (Fin r)), w ≠ 0 ∧ ∀ i, v (σ i) = τ+w*u i :=
  (atPolynomial_eq hd hl (by simpa using hr) (by simpa using hr)).trans affine_split

end FiniteHilbert.LongScalar
