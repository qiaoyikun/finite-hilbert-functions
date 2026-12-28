import FiniteHilbert.TableEntries

/-! # Reading back the list of nonzero structure constants -/

open HilbertModality
namespace FiniteHilbert

/-- All values used for reconstruction are present in these two fields. -/
structure SparseTable where
  rank : ℕ
  entries : List (IntegralTable.Item rank)

def IntegralTable.sparse (T : IntegralTable) : SparseTable := ⟨T.rank,T.entries⟩

namespace SparseTable
open IntegralTable

def lookup (S : SparseTable) (i j k : Fin S.rank) : ℤ :=
  match S.entries.find? (fun t ↦ t.1 = i ∧ t.2.1 = j ∧ t.2.2.1 = k) with
  | none => 0
  | some t => t.2.2.2

def read (S : SparseTable) (i j k : Fin S.rank) : ℤ :=
  S.lookup (min i j) (max i j) k

def decode (S : SparseTable) : IntegralTable :=
  ⟨S.rank, fun i j ↦ (List.finRange S.rank).map fun k ↦ (S.read i j k,k)⟩

def Represents {H : HF} (S : SparseTable) (a : Classes H) := S.decode.Represents a

theorem eval_decode (S : SparseTable) {d : ℕ} (B : Fin S.rank → Vec d) (i j) :
    eval B (S.decode.mul i j) = ∑ k, (S.read i j k : ℂ) • B k := by
  simp only [decode, eval, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem lookup_sparse (T : IntegralTable) (i j k : Fin T.rank) (h : i ≤ j) :
    T.sparse.lookup i j k = coeff k (T.mul i j) := by
  unfold lookup
  split
  · rename_i he
    by_contra hn
    have hm : (i,j,k,coeff k (T.mul i j)) ∈ T.entries :=
      mem_entries.mpr ⟨h,rfl,Ne.symm hn⟩
    exact (List.find?_eq_none.mp he _ hm) (by simp)
  · rename_i t he
    obtain ⟨a,b,c,z⟩ := t
    have hf := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hf
    obtain ⟨rfl,rfl,rfl⟩ := hf
    exact (mem_entries.mp hm).2.1

variable {T : IntegralTable} {H : HF} {a b : Classes H} {S : SparseTable}

theorem Represents.unique (ha : S.Represents a) (hb : S.Represents b) : a = b :=
  IntegralTable.Represents.unique ha hb

theorem Represents.rank_eq (ha : S.Represents a) : S.rank = radicalDim H :=
  IntegralTable.Represents.rank_eq ha


/-- The zero-default lookup gives every product in the radical of the algebra itself. -/
theorem Represents.basis (h : S.Represents a) :
    ∃ B : Basis (Fin S.rank) ℂ (powerSpace a.out.val 1),
      ∀ i j, (B i).val * (B j).val = ∑ k, (S.read i j k : ℂ) • (B k).val := by
  obtain ⟨B,hB⟩ := IntegralTable.Represents.basis h
  refine ⟨B,fun i j ↦ (hB i j).trans ?_⟩
  simp only [decode, eval, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

end SparseTable

namespace IntegralTable

variable {T : IntegralTable} {H : HF} {a : Classes H}

theorem Represents.sparse (h : T.Represents a) : T.sparse.Represents a := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B, fun i j ↦ ?_⟩
  change Fin T.rank at i j
  refine Eq.trans ?_ (SparseTable.eval_decode T.sparse B i j).symm
  have he : (rep a).val (B i) (B j) = (rep a).val (B (min i j)) (B (max i j)) := by
    rcases le_total i j with hij|hij
    · rw [min_eq_left hij, max_eq_right hij]
    rw [min_eq_right hij, max_eq_left hij]
    exact (rep a).property.2.1 _ _
  refine he.trans ((hB _ _).trans ?_)
  have hv := B.sum_repr (eval B (T.mul (min i j) (max i j)))
  simpa only [SparseTable.read, SparseTable.lookup_sparse T (min i j) (max i j) _ min_le_max,
    repr_eval] using hv.symm

end IntegralTable

end FiniteHilbert
