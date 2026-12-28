import FiniteHilbert.FiveClasses
import FiniteHilbert.LongScalarReadTag

/-! Only the parameter 1 has an extra double-root cover. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)


theorem exceptional :
    R he (some 1) = algebra (d := 5) (by decide) he.le (pair 3 1) := by
  symm
  apply (atPolynomial_eq (d := 5) (by decide) he
    (p := split (pair 3 1)) (by rw [split_degree]) (form_degree (some 1)).le).mpr
  refine ⟨-2,3,27,by norm_num,by norm_num,fun z ↦ ?_⟩
  simp [form,linear,constant,cubic,split_eval,Fin.prod_univ_succ,pair]
  ring

theorem Q_ne_R (t : Option ℂ) : Q he ≠ R he t := by
  obtain ⟨u,_,h⟩ := rep he t
  rw [h,Q]
  intro heq
  exact (by decide : (2 : ℕ) ≠ 3) (same_length _ he (by decide) (by decide) heq)

theorem pair_two : exponents (pair 2 1) = {1,2} := by
  ext j
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have := exponent_bounds (by decide) h
    omega
  rintro (rfl|rfl)
  · exact first_simple le_rfl
  exact mem_exponents.mpr (.inl rfl)

theorem pair_three : exponents (pair 3 1) = {1,2,3} := by
  ext j
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have := exponent_bounds (by decide) h
    omega
  rintro (rfl|rfl|rfl)
  · exact first_simple (by decide)
  · exact pair_second (r := 3) (by decide)
  exact mem_exponents.mpr (.inl rfl)


theorem ordinary {u : Vec 3} (ht : t ≠ some 1) (hu : ¬ Constant u)
    (h : R he t = algebra (d := 5) (by decide) he.le u) :
    exponents u = {1,3} := by
  have hs (i) : mult u i = 1 := by
    have := mult_pos u i
    have := mult_lt hu i
    by_contra hn
    have ha := outlier (d := 5) (u := u) (i := i) (by decide) he (by decide) (by omega)
    exact ht ((R_inj he).mp (h.trans (ha.trans (exceptional he).symm)))
  ext j
  rw [mem_exponents,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact .inr rfl
    exact .inl (hs i)
  rintro (rfl|rfl)
  · exact .inr ⟨0,hs 0⟩
  exact .inl rfl

end FiniteHilbert.LongScalar.Five
