import FiniteHilbert.QuadraticTableZ
import FiniteHilbert.OneQuadricDimensions

/-! # F3 by eliminating a square from a diagonal equation -/

open HilbertModality
namespace FiniteHilbert.OneQuadric
open SymSq IntegralTable

variable {n q : ℕ}

local instance pairEnum (n : ℕ) : FinEnum (Sym2 (Fin n)) :=
  FinEnum.ofSurjective (fun t : Fin n × Fin n ↦ s(t.1,t.2))
    fun x ↦ Sym2.inductionOn x fun i j ↦ ⟨(i,j),rfl⟩

abbrev Rest (i : Fin n) := {x : Sym2 (Fin n) // ¬x = s(i,i)}

theorem card_rest (i : Fin n) :
    Fintype.card (Rest i) = monomialCount n 2 - 1 := by
  unfold Rest
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Quad.card_sym]

def earlier (i j : Fin n) : Entry (Rest i) :=
  if h : j.val < i.val then
    term (-1) ⟨s(j,j), by simp [Sym2.eq_iff, show j ≠ i by omega]⟩
  else []

def reduction (i a b : Fin n) : Entry (Rest i) :=
  if h : s(a,b) = s(i,i) then (List.finRange n).flatMap (earlier i)
  else atom ⟨s(a,b),h⟩

def tableZ (i : Fin n) := SymSq.tableZ (reduction i)

/-- In the one-dimensional kernel the pivot coefficient is one. -/
theorem diagonal_split (i : Fin n) :
    diagonal n (i.val+1) = basis n s(i,i) +
      ∑ j : Fin n, if j.val < i.val then basis n s(j,j) else 0 := by
  have he (j : Fin n) :
      (if j.val < i.val + 1 then mul n (basisVector j) (basisVector j) else 0) =
      (if j = i then basis n s(j,j) else 0) +
      (if j.val < i.val then basis n s(j,j) else 0) := by
    rw [mul_basis]
    split_ifs <;> first | omega | simp
  simp only [diagonal, he, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem earlier_sum (A : Projection n q) (i : Fin n) (l : List (Fin n)) :
    eval (fun x : Rest i ↦ A (basis n x.val)) (l.flatMap (earlier i)) =
      -A ((l.map fun j ↦ if j.val < i.val then basis n s(j,j) else 0).sum) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons, map_add]
    by_cases h : j.val < i.val <;> simp [earlier, h, add_comm]

theorem reduction_correct (A : Projection n q) (i : Fin n)
    (hk : LinearMap.ker A = ℂ ∙ diagonal n (i.val+1)) (a b : Fin n) :
    A (basis n s(a,b)) = eval (fun x : Rest i ↦ A (basis n x.val)) (reduction i a b) := by
  unfold reduction
  split
  · rename_i hab
    rw [hab, earlier_sum, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, ← diagonal_split, ← LinearMap.mem_ker, hk]
    exact Submodule.mem_span_singleton_self _
  · simp

theorem tableZ_correct (hn : 2 ≤ n) (i : Fin n) :
    (tableZ i).Represents (diagram hn i) := by
  obtain ⟨A,ha,hk,ho⟩ := diagonal_model hn i
  exact SymSq.tableZ_correct (reduction i) A ha ho _ (card_rest i) (reduction_correct A i hk)

end FiniteHilbert.OneQuadric
