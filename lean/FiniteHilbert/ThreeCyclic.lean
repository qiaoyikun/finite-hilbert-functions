import FiniteHilbert.CyclicCoefficients

/-!
# Two coefficients in three variables

The last diagonal coefficient is also determined. Apply the
equation at three copies of A v after killing the first two rows.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable [FiniteDimensional ℂ V] {v : V}

namespace Solution
variable (C : Solution A t)

theorem third_diagonal (hv : Cyclic A v) (hn : finrank ℂ V ≤ 3)
    (h₀ : C.val v v v = 0) (h₂ : C.val v v (A (A v)) = 0) :
    C.val v (A (A v)) (A (A v)) = 0 := by
  have hh := C.equation v v v
  rw [C.cycle (A v) v v,C.last v (A v) v,h₀,mul_zero] at hh
  have h₁ : C.val v v (A v) = 0 := by linear_combination hh / 3
  have hr (y : V) : C.val v v y = 0 := by
    rw [← C.cycle]
    apply C.span_chain hv hn _ y
    intro j hj
    rw [C.cycle]
    interval_cases j <;> simp only [chain_next,show chain A v 0 = v by simp [chain]]
    · exact h₀
    · exact h₁
    exact h₂
  have ha (y : V) : C.val v (A v) y = 0 := by
    have he := C.equation v v y
    rw [C.first (A v) v,hr,hr,mul_zero,add_zero] at he
    linear_combination he / 2
  have hb : C.val (A v) (A v) (A v) = 0 := by
    have he := C.equation v (A v) (A v)
    rw [C.last v (A (A v)),ha,ha,mul_zero,add_zero,add_zero] at he
    exact he
  have hc : C.val (A v) (A v) (A (A v)) = 0 := by
    have he := C.equation (A v) (A v) (A v)
    rw [C.cycle (A (A v)) (A v),C.last (A v) (A (A v)),hb,mul_zero] at he
    linear_combination he / 3
  have he := C.equation v (A v) (A (A v))
  rw [hc,ha,ha,mul_zero,zero_add,add_zero] at he
  exact he

end Solution


theorem ternary_cyclic (hn : finrank ℂ V ≤ 3)
    (h : ∀ a, finrank ℂ (A.eigenspace a) ≤ 1) (t : ℂ) : Bounds A t 2 := by
  obtain ⟨v,hv⟩ := cyclic h
  refine ⟨{(v,v,v),(v,v,A (A v))},(Set.finite_singleton _).insert _,?_,fun C hc ↦ ?_⟩
  · refine (Set.ncard_insert_le _ _).trans (by simp)
  have h₀ : C.val v v v = 0 := hc _ (Set.mem_insert _ _)
  have h₂ : C.val v v (A (A v)) = 0 := hc _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have he : chosen 3 = {(0,0),(0,2),(2,2)} := by decide
  apply C.controls hv hn
  rw [he]
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact h₀
  · exact h₂
  exact C.third_diagonal hv hn h₀ h₂

end FiniteHilbert.Terminal.Cubic
