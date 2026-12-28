import FiniteHilbert.IntegralTable

/-! Sparse integer rows on a computable finite index set. -/
open HilbertModality Module
namespace FiniteHilbert.IntegralTable

variable {ι V : Type} [AddCommGroup V] [Module ℂ V]

def encode [FinEnum ι] (f : ι → ℤ) : Entry ι :=
  (FinEnum.toList ι).flatMap (fun i ↦ term (f i) i)

theorem eval_flat (v : ι → V) (f : ι → ℤ) (l : List ι) :
    eval v (l.flatMap fun i ↦ term (f i) i) =
      (l.map fun i ↦ (f i : ℂ) • v i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,eval_append,eval_term,ih,List.map_cons,List.sum_cons]

theorem eval_encode [FinEnum ι] [Fintype ι] (v : ι → V) (f : ι → ℤ) :
    eval v (encode f) = ∑ i, (f i : ℂ) • v i := by
  classical
  have he : (FinEnum.toList ι).toFinset = Finset.univ := by
    ext i
    simp [FinEnum.mem_toList]
  rw [encode,eval_flat,← List.sum_toFinset _ FinEnum.nodup_toList,he]

end FiniteHilbert.IntegralTable
