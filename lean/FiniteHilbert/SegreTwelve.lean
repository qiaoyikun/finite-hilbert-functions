import FiniteHilbert.SegreClassification
import FiniteHilbert.SegreScoreChange

/-! Twelve pairwise inequivalent regular pencils with a repeated root. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

def symbol : Fin 12 → String :=
  !["211","31","22","(11)11","4","(21)1","2(11)","(31)","(11)(11)","(111)1","(22)","(211)"]

def table : Fin 12 → Blocks ℂ :=
  ![[(0,2),(1,1),(2,1)],
    [(0,3),(1,1)],
    [(0,2),(1,2)],
    [(0,1),(0,1),(1,1),(2,1)],
    [(0,4)],
    [(0,2),(0,1),(1,1)],
    [(0,2),(1,1),(1,1)],
    [(0,3),(0,1)],
    [(0,1),(0,1),(1,1),(1,1)],
    [(0,1),(0,1),(0,1),(1,1)],
    [(0,2),(0,2)],
    [(0,2),(0,1),(0,1)]]

def scores : Fin 12 → ℕ × ℕ :=
  ![(6,6),(10,10),(8,8),(4,6),(16,16),(6,10),(6,8),(10,16),(4,8),(4,10),(8,16),(6,16)]

theorem table_size (i : Fin 12) : size (table i) = 4 := by
  fin_cases i <;> rfl

theorem table_score (i : Fin 12) : score (table i) = scores i := by
  fin_cases i <;> norm_num [table,scores]

theorem table_valid (i : Fin 12) : valid (table i) := by
  fin_cases i <;> norm_num [table]

theorem table_admissible (i : Fin 12) : Admissible (table i) := by
  refine ⟨table_valid i,fun t ↦ ?_⟩
  rw [table_size]
  by_cases h : 0 = t
  · subst t
    fin_cases i <;> norm_num [table]
  fin_cases i <;> simp [table,h] <;> split_ifs <;> omega

theorem score_injective : Function.Injective scores :=
  show ∀ i j : Fin 12, scores i = scores j → i = j from by decide

theorem repeated_score (i : Fin 12) : (scores i).2 ≠ 4 := by
  revert i
  decide

def entry (i : Fin 12) : Lists 4 := ⟨table i,table_admissible i,table_size i⟩
def discrete (i : Fin 12) := (entry i).point

theorem table_represents (i : Fin 12) : Represents (table i) (discrete i) :=
  (entry i).represents

theorem discrete_injective : Function.Injective discrete := by
  intro i j h
  have hs := (((table_represents i).eq_iff (table_represents j)).mp h).score_eq
  rw [table_score,table_score] at hs
  exact score_injective hs

end FiniteHilbert.Segre.Four
