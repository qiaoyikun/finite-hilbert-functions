import FiniteHilbert.SegreUnique
import Mathlib.Tactic.Ring

/-! The two sums of squares of multiplicities, before and after combining equal roots. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} {L M : Blocks K} {s t : K}

def blockSquare (L : Blocks K) : ℕ := (L.map fun x ↦ x.2^2).sum
def total (L : Blocks K) (t : K) : ℕ := (L.map fun x ↦ if x.1 = t then x.2 else 0).sum
def rootSquare (L : Blocks K) : ℕ := (L.map fun x ↦ x.2*total L x.1).sum

def score (L : Blocks K) := (blockSquare L,rootSquare L)

@[simp] theorem total_nil (t : K) : total [] t = 0 := rfl
@[simp] theorem total_cons (a : K) (m : ℕ) (L : Blocks K) (t : K) :
    total ((a,m)::L) t = (if a = t then m else 0) + total L t := rfl

@[simp] theorem score_nil : score ([] : Blocks K) = (0,0) := rfl

theorem score_perm (h : L.Perm M) : score L = score M := by
  have ht : total L = total M := funext fun _ ↦ (h.map _).sum_eq
  unfold score rootSquare
  rw [ht]
  exact Prod.ext (h.map _).sum_eq (h.map _).sum_eq

theorem total_mul (L : Blocks K) (a : K) (m : ℕ) :
    (L.map (fun x ↦ x.2 * (if a = x.1 then m else 0))).sum = m * total L a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨u,n⟩ := x
    simp only [List.map_cons,List.sum_cons,total_cons,ih,mul_add]
    by_cases h : a = u
    · simp [h,mul_comm]
    simp [h,Ne.symm h]

theorem root_cons (a : K) (m : ℕ) (L : Blocks K) :
    rootSquare ((a,m)::L) = m^2 + 2*m*total L a + rootSquare L := by
  have he : (L.map fun x ↦ x.2 * total ((a,m)::L) x.1).sum =
      m * total L a + rootSquare L := by
    rw [← total_mul]
    unfold rootSquare
    simp only [total_cons,mul_add]
    exact List.sum_map_add
  simp only [rootSquare,List.map_cons,List.sum_cons] at he ⊢
  rw [he,total_cons,if_pos rfl]
  ring

@[simp] theorem score_cons (a : K) (m : ℕ) (L : Blocks K) :
    score ((a,m)::L) =
      (m^2+(score L).1,m^2+2*m*total L a+(score L).2) := by
  rw [score,root_cons]
  rfl

end FiniteHilbert.Segre
