import FiniteHilbert.MomentRecenter
import FiniteHilbert.MomentCanonical

/-! Read the translated marked polynomial from the original coefficients. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n k i : ℕ}
variable {φ : K →+* ℂ} {u : Fin d → ℂ} {S : System d K}
variable {A B : Array K} {z : ℂ}

open BinaryForms

def System.ascending (S : System d K) : ℕ → K := fun j ↦ S.coeff (d-j)

theorem Represents.ascending (h : Represents φ S u) :
    Reads φ d S.ascending (LongScalar.split u) := by
  refine ⟨(LongScalar.split_degree _).le,fun j hj ↦ ?_⟩
  rw [System.ascending,h.coeff _ (Nat.sub_le _ _),reversed _ (Nat.sub_le _ _),
    Nat.sub_sub_self hj]

/-- The coefficient at j is the translated coefficient at d-j. -/
def System.mark (S : System d K) : Cached (Array K) :=
  let q := memo d (fun j ↦ const d (S.ascending j))
  let f := S.shift d q S.variableValue
  memo d fun j ↦ if j ≤ d then f (d-j) else const d 0

theorem Represents.mark (h : Represents φ S u) (i : Fin d) :
    observe d φ (u i) S.mark = (Marked.polynomial (-u) (-(u i))).coeff := by
  have hd : 0 < d := by have := i.isLt; omega
  let a := fun j ↦ const d (S.ascending j)
  have ha : Reads (RingHom.id ℂ) d (observe d φ (u i) a) (LongScalar.split u) := by
    refine ⟨h.ascending.bound,fun j hj ↦ ?_⟩
    simp only [RingHom.id_apply,observe,a,val_const hd,h.ascending.coeff j hj]
  funext j
  simp only [System.mark,memo_eq,observe]
  split
  · rename_i hj
    rw [h.shift,h.variableValue,← mark_coeff _ _ hj]
    simpa only [RingHom.id_apply,ha.eq] using
      shift_coeff (RingHom.id ℂ) d (observe d φ (u i) a) (u i) (d-j)
  · rename_i hj
    rw [val_const hd,map_zero,coeff_eq_zero_of_natDegree_lt
      ((Marked.bound _ _).trans_lt (lt_of_not_ge hj))]

end FiniteHilbert.Moments
