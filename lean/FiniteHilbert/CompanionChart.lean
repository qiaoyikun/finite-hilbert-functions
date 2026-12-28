import FiniteHilbert.CompanionOrbit

/-! A change of output chart on the whole parameter line, including its pole. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

def toSlope (w : ℂ) : ℂ := if w = -1 then 4/3 else 2*w/(1+w)

theorem ordinary_chart (h : w ≠ -1) :
    family (2*w/(1+w)) ∈ lawOrbit (Pencil.law w) := by
  have hn : 1+w ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h
  refine family_of_directions (A := ![1,0]) (B := ![1,2])
    (s := ![1,1,2,1+w]) (u := ![0,2,1,2*w/(1+w)]) ?_ ?_ ?_ ?_
  · intro a b he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    simp at h₀ h₁
    exact ⟨by linear_combination h₀-h₁,h₁⟩
  · intro i
    fin_cases i <;> norm_num [hn]
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;> simp [directions,mul_div_cancel₀ _ hn] <;> ring
  exact List.Perm.cons _ (.swap ..)

theorem pole_chart : family (4/3) ∈ lawOrbit (Pencil.law (-1)) := by
  refine family_of_directions (A := ![2,2]) (B := ![-1,-2])
    (s := ![2,-1,1,3]) (u := ![1,2,0,4/3]) ?_ ?_ ?_ ?_
  · intro a b he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    simp at h₀ h₁
    exact ⟨by linear_combination h₀-h₁/2,by linear_combination h₀-h₁⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [directions]
  exact List.perm_middle (l₁ := [(1,1),(2,1)]) (l₂ := [(4/3,1)])

theorem companion_orbit (w : ℂ) : lawOrbit (Pencil.law w) = lawOrbit (family (toSlope w)) := by
  unfold toSlope
  split
  · subst w; exact (lawOrbit_eq pole_chart).symm
  exact (lawOrbit_eq (ordinary_chart ‹_›)).symm

end FiniteHilbert.Segre.Four.Chart
