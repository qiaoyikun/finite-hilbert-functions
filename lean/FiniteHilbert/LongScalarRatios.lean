import FiniteHilbert.LongScalarList

/-!
# A choice-free set of parameters

The ratio with a repeated denominator is interpreted as zero in the field.
Such ratios contribute no parameters.
-/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

/-- Coordinates after sending the j-th and k-th entries to 0 and 1. -/
def chart (u : Vec r) (j k : Fin r) : Vec r := fun i ↦ (u i-u j)/(u k-u j)

def ratios (u : Vec r) : Set ℂ :=
  Set.range fun p : Fin r × Fin r × Fin r ↦ chart u p.1 p.2.1 p.2.2

theorem ratios_finite (u : Vec r) : (ratios u).Finite := Set.finite_range _

theorem chart_mem (u : Vec r) (i j k : Fin r) : chart u j k i ∈ ratios u :=
  ⟨(j,k,i),rfl⟩

theorem chart_natural (σ : ℂ ≃+* ℂ) (u : Vec r) (i j k : Fin r) :
    chart (σ ∘ u) j k i = σ (chart u j k i) := by simp [chart,map_div₀]

theorem chart_relabel {v : Vec r} {τ w : ℂ} {ρ : Equiv.Perm (Fin r)} (hw : w ≠ 0)
    (h : ∀ i, v (ρ i) = τ+w*u i) (i j k : Fin r) :
    chart v (ρ j) (ρ k) (ρ i) = chart u j k i := by
  simp only [chart,h,add_sub_add_left_eq_sub,← mul_sub,mul_div_mul_left _ _ hw]

theorem algebra_chart (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2)
    {j k : Fin r} (hk : u k ≠ u j) :
    algebra hd hl.le u = algebra hd hl.le (chart u j k) := by
  symm
  refine (algebra_eq hd hl hr).mpr ⟨u j,u k-u j,Equiv.refl _,sub_ne_zero.mpr hk,?_⟩
  intro i
  rw [Equiv.refl_apply,chart,mul_div_cancel₀ _ (sub_ne_zero.mpr hk)]
  ring

theorem algebra_constant (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2)
    (hc : ∀ i j, u i = u j) : algebra hd hl.le u = algebra hd hl.le (0 : Vec r) := by
  apply (algebra_eq hd hl hr).mpr
  by_cases hh : Nonempty (Fin r)
  · obtain ⟨j⟩ := hh
    exact ⟨-u j,1,Equiv.refl _,one_ne_zero,fun i ↦ by simp [hc i j]⟩
  exact ⟨0,1,Equiv.refl _,one_ne_zero,fun i ↦ (hh ⟨i⟩).elim⟩

end FiniteHilbert.LongScalar
