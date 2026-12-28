import FiniteHilbert.LongScalarTargets
import FiniteHilbert.LongScalarSpecialization

/-! Necessity for the specialization order, including the zero polynomial. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open Polynomial

variable (hd : 2 ≤ d) (hl : d < e)

theorem roots_limit {q : ℂ[X]} (hr : r ≤ d-2)
    (hq : q.natDegree ≤ d-2) (hn : q.eval 0 ≠ 0)
    (h : atPolynomial hd hl.le q ≤ algebra hd hl.le u) :
    SampleLimit (moves u) (normalize q) := by
  intro f hf
  apply law_test hd hl (p := split u) (by simpa using hr) hq hn h f
  intro a b hb ha
  obtain ⟨v,hv,he⟩ := move_exists hb ha
  have hh : (fun z ↦ (split u).eval (a+b*z) / (split u).eval a) = samples v := by
    ext z
    rw [he,mul_div_cancel_left₀ _ ha]
  rw [hh]
  exact hf _ hv

theorem minimal {a : Classes (hilbert d e)} (h : a ≤ origin hd hl.le) :
    a = origin hd hl.le := by
  by_contra hn
  obtain ⟨q,hq,hn0,rfl⟩ := shift_off hd hl hn
  have hc := law_test hd hl (p := 0) (by simp) hq hn0 h 1
    (fun _ _ _ hp ↦ (hp eval_zero).elim)
  simp at hc

theorem necessary {a : Classes (hilbert d e)}
    (hr : r ≤ d-2) (h : a ≤ algebra hd hl.le u) :
    a = algebra hd hl.le u ∨ a = origin hd hl.le ∨ a = monoClass hd hl.le 0 ∨
    ∃ j ∈ exponents u, a = monoClass hd hl.le j := by
  by_cases hn : a = origin hd hl.le
  · exact .inr (.inl hn)
  obtain ⟨p,hp,hn0,rfl⟩ := shift_off hd hl hn
  rcases sample_targets hd hl hr hp hn0 (roots_limit hd hl hr hp hn0 h) with he|he
  · exact .inl he
  exact .inr (.inr he)

theorem mono_necessary {a : Classes (hilbert d e)}
    (hr : r ≤ d-2) (h : a ≤ monoClass hd hl.le r) :
    a = monoClass hd hl.le r ∨ a = origin hd hl.le ∨ a = monoClass hd hl.le 0 := by
  rcases necessary hd hl hr h with he|he|he|⟨j,hj,hj'⟩
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr he)
  rw [single_exponent (by intro i j; rfl),Finset.mem_singleton] at hj
  exact .inl (hj ▸ hj')

end FiniteHilbert.LongScalar
