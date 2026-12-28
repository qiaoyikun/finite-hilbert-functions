import FiniteHilbert.FixedMinorRanks

/-! For the singular classes whose minors span a line, use the upper left corner. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

def ternaryIndex (i : Fin 8) := sing i.succ

theorem ternary_rep (i : Fin 8) :
    law (ternaryZ i).realize ∈ orbit (fixed (ternaryIndex i)) := by
  rw [ternaryIndex,fixed_sing]
  exact ternary_integral i

noncomputable def topThree (i : Fin 8) : Forms 2 :=
  coord (ternaryZ i).realize triples (0,0)

noncomputable def topTwo (i : Fin 8) : Forms 2 :=
  coord (ternaryZ i).realize pairs (0,0)

theorem topThree_mem (i : Fin 8) :
    topThree i ∈ system (ternaryZ i).realize 3 := mem _ _ _

theorem topTwo_mem (i : Fin 8) :
    topTwo i ∈ system (ternaryZ i).realize 2 := mem _ _ _

def typeThree (i : Fin 8) : ℕ := if i = 0 then 2 else if i.val ≤ 2 then 1 else 0

def cubicForm (t : ℕ) (x y : ℂ) : ℂ :=
  if t = 2 then 2*y*(4*y^2-x^2) else if t = 1 then -2*x^2*y else -2*y^3

theorem three_value (i : Fin 8) (hi : i.val < 5) (x y : ℂ) :
    topThree i (point x y) = cubicForm (typeThree i) x y := by
  fin_cases i <;> first | (exfalso; revert hi; decide) |
    (simp [topThree,coord,minor,Matrix.det_fin_three,MatrixPair.realize,tensor_pencil,
      point_apply,← Gram.matrix_apply,triples,ternaryZ,Gram.map,Gram.matrix,cubicForm,typeThree]
     ring)

theorem two_value (i : Fin 8) (hi : 6 ≤ i.val) (x y : ℂ) :
    topTwo i (point x y) = if i = 6 then 4*x*y else -y^2 := by
  fin_cases i <;> first | (exfalso; revert hi; decide) |
    (simp [topTwo,coord,minor,Matrix.det_fin_two,MatrixPair.realize,tensor_pencil,
      point_apply,← Gram.matrix_apply,pairs,ternaryZ,Gram.map,Gram.matrix]
     ring)

theorem three_ne (i : Fin 8) (hi : i.val < 5) : topThree i ≠ 0 := by
  intro h
  have he := congrFun h (point 1 1)
  rw [three_value i hi] at he
  unfold cubicForm at he
  split_ifs at he <;> norm_num at he

theorem two_ne (i : Fin 8) (hi : 6 ≤ i.val) : topTwo i ≠ 0 := by
  intro h
  have he := congrFun h (point 1 1)
  rw [two_value i hi] at he
  split_ifs at he <;> norm_num at he

theorem ternary_three (i : Fin 8) (hi : i.val < 5) : (fixedRanks (ternaryIndex i)).2 = 1 := by
  fin_cases i <;> revert hi <;> decide

theorem ternary_two (i : Fin 8) (hi : 6 ≤ i.val) : (fixedRanks (ternaryIndex i)).1 = 1 := by
  fin_cases i <;> revert hi <;> decide

end FiniteHilbert.Segre.Four.Probe
