import FiniteHilbert.PartitionTableRow

/-! A table of partition numbers through the requested size. -/
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}

def countRows (n : ℕ) : ℕ → Array ℕ
  | 0 => (Array.range (n+1)).map fun j ↦ if j = 0 then 1 else 0
  | i+1 => countRow (countRows n i) (n-i) (n+1)

def countTable (n : ℕ) := countRows n n

theorem table_size (n : ℕ) : (countTable n).size = n+1 := by
  cases n with
  | zero => simp [countTable,countRows]
  | succ n => rw [countTable,countRows,countRow_size]

theorem countRows_spec (hi : i ≤ n) (m : ℕ) (hm : m ≤ n) :
    (countRows n i).getD m 0 = restricted (n+1-i) m := by
  induction i generalizing m with
  | zero =>
    rw [countRows,Array.getD_eq_getD_getElem?,Array.getElem?_map,
      Array.getElem?_eq_getElem (by rw [Array.size_range]; omega),Array.getElem_range,
      restricted_base (by omega)]
    rfl
  | succ i ih =>
    rw [countRows,show n+1-(i+1) = n-i by omega]
    refine countRow_spec (by omega) (fun j hj ↦ ?_) _ (by omega)
    rw [ih (by omega) j (by omega),show n+1-i = n-i+1 by omega]

theorem table_spec (hm : m ≤ n) : (countTable n).getD m 0 = partCount m := by
  rw [countTable,countRows_spec le_rfl m hm,show n+1-n = 1 by omega,restricted_one]

end FiniteHilbert.Segre.Collision
