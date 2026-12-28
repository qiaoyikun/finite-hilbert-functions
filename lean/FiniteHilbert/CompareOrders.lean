import FiniteHilbert.OrderCriterion

/-!
# A decision procedure for comparing finite Hasse orders

Only the two Hilbert functions are read. Neither the flags nor the
vertices of the diagrams need to be enumerated.
-/

open HilbertModality
namespace FiniteHilbert.Calculator

variable {H K : HF}

def order? (H : HF) : Option OrderShape := (row? H).map Row.orderShape

def sameOrder? (H K : HF) : Option Bool := do
  let x ← order? H
  let y ← order? K
  return decide (x = y)

theorem order_of_row (r : Row H) : order? H = some r.orderShape := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((row?_isSome H).mpr r.shape)
  have he := (OrderShape.shape_iff s r).mp ⟨OrderIso.refl _⟩
  rw [order?, hs, Option.map_some, he]

theorem order_isSome (H : HF) :
    (order? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [order?, Option.isSome_map, row?_isSome, finite_list]

theorem sameOrder_isSome (H K : HF) :
    (sameOrder? H K).isSome ↔
      (Nonempty (Classes H) ∧ Finite (Classes H)) ∧
      (Nonempty (Classes K) ∧ Finite (Classes K)) := by
  rw [← order_isSome, ← order_isSome]
  cases h : order? H <;> cases k : order? K <;> simp [sameOrder?,h,k]

theorem sameOrder_correct (r : Row H) (s : Row K) :
    sameOrder? H K = some true ↔ Nonempty (Classes H ≃o Classes K) := by
  simp [sameOrder?, order_of_row r, order_of_row s, OrderShape.shape_iff r s]

theorem sameOrder_false (r : Row H) (s : Row K) :
    sameOrder? H K = some false ↔ ¬Nonempty (Classes H ≃o Classes K) := by
  simp [sameOrder?, order_of_row r, order_of_row s, OrderShape.shape_iff r s]

end FiniteHilbert.Calculator
