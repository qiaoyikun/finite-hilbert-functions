import FiniteHilbert.ScalarExchange
import FiniteHilbert.SplitValencies

/-! Transfer for the *actual* specialization order on the
classes with models. The least vertex is included throughout. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

open FirstOrder Diagrams Moduli

include he

theorem induced_arrow (k : Subfield ℂ) (x y : vertices k n e) :
    Arrow x y ↔ Arrow x.val y.val := by
  constructor
  · intro h
    exact ⟨h.1,fun c hl hu ↦ h.2 (c := ⟨c,model_lower he k hu.le x.property⟩) hl hu⟩
  exact fun h ↦ ⟨h.1,fun c ↦ h.2 (c := c.val)⟩

theorem elementary (k : Subfield ℂ) : (subdiagram (vertices k n e)).IsElementary :=
  (exchange he k).elementary

theorem transfer (k : Subfield ℂ) {r : ℕ} (p : language.Formula (Fin r))
    (t : Fin r → subdiagram (vertices k n e)) :
    p.Realize (fun i ↦ (t i).val) ↔ p.Realize t :=
  elementary he k p t

theorem witness_count (k : Subfield ℂ) {r : ℕ} (p : language.BoundedFormula Empty (r+1))
    (t : Fin r → Space n e) (ht : ∀ i, t i ∈ vertices k n e) :
    let A := {a | p.Realize default (Fin.snoc t a)}
    (A.Finite → A ⊆ vertices k n e) ∧
    (A.Infinite → Nonempty (↥(A ∩ vertices k n e) ≃ k)) :=
  (exchange he k).witness_count (models_algebraic k _) p t ht

theorem valencies_over (k : Subfield ℂ) (x : vertices k n e) :
    ({y : vertices k n e | Arrow y x}.encard,{y : vertices k n e | Arrow x y}.encard) =
      valencies x.val :=
  (exchange he k).valencies_over (models_algebraic k _) (induced_arrow he k) x

theorem sources_over (k : Subfield ℂ) (x : vertices k n e) [Infinite (Sources x.val)] :
    Nonempty ({y : vertices k n e // Arrow y x} ≃ k) :=
  (exchange he k).sources_over (models_algebraic k _) (induced_arrow he k) x

end Projection

end FiniteHilbert.LongScalar
