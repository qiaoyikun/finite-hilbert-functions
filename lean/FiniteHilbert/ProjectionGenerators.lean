import FiniteHilbert.PointProjection
import FiniteHilbert.TerminalQuotient
import FiniteHilbert.MonomialEvaluation

/-! A spanning criterion for multiplication tables of arbitrary quotients. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {b : Space H} {a : Classes H} {A : LocalModel}

theorem quotient_point (h : classOf b = a) : Nonempty (QuotientMap b a.out.val) := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point h
  exact ⟨π,hs,hk,hm⟩

namespace QuotientMap

variable (Q : QuotientMap b A)

theorem generators (S : Submodule ℂ A.carrier)
    (hX : ∀ i, Q.π (truncVar H i) ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : powerSpace A 1 ≤ S := by
  let g := Q.π.comp (proj H)
  have hs : Function.Surjective g :=
    Q.onto.comp (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H))
  refine (Monomial.positive_span g hs Q.in_radical).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,hw,rfl⟩
  change g (Monomial.mon w) ∈ S
  induction w using Multiset.induction_on with
  | empty => exact False.elim (hw rfl)
  | cons i w ih =>
    rw [← Multiset.singleton_add,Monomial.mon_add,Monomial.mon_letter,map_mul]
    by_cases h : w = 0
    · rw [h,Monomial.mon_zero,map_one,mul_one]
      exact hX i
    exact hm _ (hX i) _ (ih h)

end QuotientMap

end FiniteHilbert.Terminal
