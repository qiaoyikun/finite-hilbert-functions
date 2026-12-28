import FiniteHilbert.FiveParameter
import FiniteHilbert.LongScalarIncoming

/-! The cubic family and its distinguished values as actual algebra classes. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)


def R (t : Option ℂ) := atPolynomial (d := 5) (by decide) he.le (form t)

def Q := algebra (d := 5) (by decide) he.le (pair 2 1)

theorem form_degree (t : Option ℂ) : (form t).natDegree = 3 := cubic_degree _ _

theorem R_inj : R he s = R he t ↔ s = t :=
  (atPolynomial_eq _ he (form_degree s).le (form_degree t).le).trans form_inj

theorem centered_zero {u : Vec 3} (hu : ∑ i, u i = 0) (hc : Constant u) : u = 0 := by
  funext i
  have hz : (3 : ℂ)*u i = 0 := by
    calc
      _ = ∑ _j : Fin 3, u i := by simp
      _ = ∑ j, u j := Finset.sum_congr rfl fun j _ ↦ hc i j
      _ = _ := hu
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem split_zero : split (0 : Vec 3) = X^3 := by simp [split]

theorem form_roots (t : Option ℂ) : ∃ u : Vec 3, ¬ Constant u ∧ form t = split u := by
  obtain ⟨u,hu,he⟩ := cubic_roots (linear t) (constant t)
  refine ⟨u,fun hc ↦ ?_,he⟩
  rw [centered_zero hu hc,split_zero] at he
  rcases nonzero_pair t with h|h
  · apply h
    rw [← cubic_linear (linear t) (constant t),he,coeff_X_pow,if_neg (by decide)]
  · apply h
    rw [← cubic_low (linear t) (constant t),he,coeff_X_pow,if_neg (by decide)]

theorem rep (t : Option ℂ) :
    ∃ u : Vec 3, ¬ Constant u ∧ R he t = algebra (d := 5) (by decide) he.le u := by
  obtain ⟨u,hu,h⟩ := form_roots t
  exact ⟨u,hu,congrArg (atPolynomial _ he.le) h⟩


theorem realized {u : Vec 3} (hu : ¬ Constant u) :
    ∃ t, algebra (d := 5) (by decide) he.le u = R he t := by
  obtain ⟨v,hv,ha⟩ := centered (d := 5) (by decide) he (by decide) u
  let p := (split v).coeff 1
  let q := (split v).coeff 0
  have hh : split v = cubic p q := depressed hv
  have hn : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! heq
    have hs : split v = split (0 : Vec 3) := by
      rw [hh,heq.1,heq.2,split_zero]
      simp [cubic]
    have he' : algebra (d := 5) (by decide) he.le u = monoClass (d := 5) (by decide) he.le 3 :=
      ha.trans (congrArg (atPolynomial _ he.le) hs)
    exact hu ((mono_eq _ he (by decide) (by decide)).mp he').2
  refine ⟨parameter p q,ha.trans ?_⟩
  rw [algebra,R,hh]
  exact (atPolynomial_eq _ he (cubic_degree p q).le (form_degree _).le).mpr (normal_form hn)

end FiniteHilbert.LongScalar.Five
