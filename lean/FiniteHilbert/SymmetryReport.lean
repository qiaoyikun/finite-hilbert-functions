import FiniteHilbert.SymmetryPrinted

/-!
# Certified symmetry query

The columns are the number of order automorphisms and their
independent generators. Each generator acts simultaneously on all
its pairs. No diagram needs to be materialized by the query.
-/

open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

open Calculator

structure Report where
  count : ℕ
  swaps : Recipe
  deriving DecidableEq, Repr

def report (r : Row H) : Report := ⟨2^(generators r).length,generators r⟩

def report? (H : HF) := (row? H).map report

theorem generators_length (r : Row H) : (generators r).length = rank r.orderShape := by
  obtain ⟨m,_⟩ := printed r
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (m.size.symm.trans (size r))

theorem report_count (r : Row H) : (report r).count = Nat.card (Classes H ≃o Classes H) :=
  (congrArg (fun v ↦ (2 : ℕ)^v) (generators_length r)).trans (size r).symm

theorem report_defined (H : HF) : (report? H).isSome ↔
    Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [report?,Option.isSome_map,row?_isSome,finite_list]

theorem report_correct {a : Report} (ha : report? H = some a) :
    a.count = Nat.card (Classes H ≃o Classes H) ∧
    a.count = 2^a.swaps.length ∧
    ∃ r : Row H, row? H = some r ∧ Describes a.swaps (display r) ∧
      ∀ e : Classes H ≃o Classes H, ∃! b : Bits a.swaps.length, ∀ x,
        applyBits a.swaps (List.ofFn b) (display r x) = display r (e x) := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ⟨report_count r,rfl,r,hr,printed r,unique_bits r⟩

end FiniteHilbert.Symmetry
