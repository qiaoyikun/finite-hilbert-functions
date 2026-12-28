import FiniteHilbert.LevelFields

/-! A linear multiplicity factor selects a root over the field of coefficients. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

def linearAt (rows : Grid K) (m : ℕ) : Option K :=
  let r := rows.getD (m-1) []
  if 0 < m ∧ r.length = 2 then some (-r.getD 0 0) else none

def selectRoot (d : ℕ) (B : Grid K) (m : ℕ) : Option K :=
  linearAt (factors d B) m

theorem row_entries (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hd : m ≤ d) :
    let r := (factors d B).getD (m-1) []
    r.length = (levelPoly u t m).natDegree + 1 ∧
      φ (r.getD 0 0) = (levelPoly u t m).coeff 0 := by
  have he := factor_row ht hb hm hd
  have hl := congrArg List.length he
  simp only [List.length_map,polyRow,List.length_ofFn] at hl
  refine ⟨hl,?_⟩
  have h₀ (l : List K) : (l.map φ).getD 0 0 = φ (l.getD 0 0) := by cases l <;> simp
  rw [← h₀,he,polyRow]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dif_pos (Nat.succ_pos _),Option.getD_some]

theorem select_some (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hd : m ≤ d) :
    (selectRoot d B m).isSome ↔ (Marked.vectors u (· = m)).card = 1 := by
  have he := (row_entries ht hb hm hd).1
  simp only [selectRoot,linearAt,he,level_degree ht,hm,true_and]
  split <;> simp_all

theorem select_level (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hd : m ≤ d) (ha : selectRoot d B m = some a) :
    (levelPoly u t m).eval (φ a) = 0 := by
  obtain ⟨hl,he⟩ := row_entries ht hb hm hd
  simp only [selectRoot,linearAt,hm,true_and,hl] at ha
  split at ha
  · rename_i h
    have hdeg : (levelPoly u t m).natDegree = 1 := by omega
    have hc := (level_monic u t m).coeff_natDegree
    rw [hdeg] at hc
    rw [← Option.some.inj ha,map_neg,he,eval_eq_sum_range,hdeg]
    simp [Finset.sum_range_succ,hc]
  cases ha

end FiniteHilbert.Moments
