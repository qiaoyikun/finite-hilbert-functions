import FiniteHilbert.RankColumns

/-! Division-free elimination, including the empty list and dimension zero. -/
open Module
namespace FiniteHilbert.ColumnRank

variable {K R : Type*} {n : ℕ}
variable [CommRing R] [DecidableEq R] [Field K]

def count : {n : ℕ} → List (Fin n → R) → ℕ
  | 0, _ => 0
  | _+1, xs =>
    match xs.find? (fun x ↦ decide (x 0 ≠ 0)) with
    | none => count (xs.map fun y i ↦ y i.succ)
    | some x => count (xs.map (step x)) + 1

theorem count_eq (φ : R →+* K) (hi : Function.Injective φ) (xs : List (Fin n → R)) :
    count xs = finrank K (space φ xs) := by
  induction n with
  | zero => rw [count,Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    rw [count]
    split
    next h =>
      rw [space_skip φ xs,ih]
      simpa using List.find?_eq_none.mp h
    next x h =>
      have hx := List.mem_of_find?_eq_some h
      have hn : φ (x 0) ≠ 0 := by
        rw [← map_zero φ,hi.ne_iff]
        simpa using List.find?_some h
      rw [space_pivot φ xs hx hn,ih]

theorem columns {ι : Type*} (b : List ι) (hb : ∀ i, i ∈ b) (φ : R →+* K)
    (hi : Function.Injective φ) (f : ι → Fin n → R) :
    count (b.map f) = finrank K (Submodule.span K (Set.range (extend φ ∘ f))) := by
  rw [count_eq φ hi,space]
  have he : {x | x ∈ b.map f} = Set.range f := by
    ext x
    simp [hb]
  rw [he,Set.range_comp]

end FiniteHilbert.ColumnRank
