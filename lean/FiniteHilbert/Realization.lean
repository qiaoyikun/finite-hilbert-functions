import FiniteHilbert.Rows
import FiniteHilbert.Components

/-!
# From labels to isomorphism classes

The assertion Realized involves all algebras of the given Hilbert function,
and the order on the right is defined by vanishing of polynomials on orbits.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Row

variable {H : HF} {r : Row H}

/-- The geometric assertion of Theorem 1.1 for one row. -/
def Realized (r : Row H) : Prop := Nonempty (r.diagram.V ≃o Classes H)

/-- The order isomorphism is equivalent to the asserted path criterion. -/
theorem realized_iff_paths (r : Row H) :
    r.Realized ↔ ∃ e : r.diagram.V ≃ Classes H, ∀ a b,
      Degenerates (rep (e a)).val (rep (e b)).val ↔ Relation.ReflTransGen Arrow a b := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun a b ↦ (le_iff _ _).symm.trans
      (e.le_iff_le.trans (reach_iff a b).symm)⟩
  rintro ⟨e, h⟩
  exact ⟨⟨e, fun {a b} ↦ (le_iff _ _).trans ((h b a).trans (reach_iff b a))⟩⟩

theorem Realized.counts (h : r.Realized) : Statistics (Classes H) r.numbers r.peaks :=
  h.elim fun e ↦ r.statistics.transport e

theorem Realized.closed (h : r.Realized) :
    Nat.card {a : Classes H // ClosedOrbit a} = 1 :=
  (Nat.card_congr (closedOrbitEquiv H)).trans h.counts.minima

theorem Realized.components (h : r.Realized) :
    Nat.card (Components H) = r.peaks := by
  obtain ⟨e⟩ := h
  haveI : Finite (Classes H) := Finite.of_equiv _ e.toEquiv
  exact (Nat.card_congr (componentEquiv H).symm).trans (r.statistics.transport e).maxima

theorem Realized.irreducible (h : r.Realized) :
    (equations (X H)).IsPrime ↔ r.peaks = 1 := by
  haveI : Finite (Classes H) := Finite.of_equiv _ h.some.toEquiv
  rw [irreducible_locus_iff, ← h.counts.maxima]
  constructor
  · rintro ⟨x,hx⟩
    exact one_max_of_top _ hx
  intro he
  obtain ⟨hs, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp he
  refine ⟨a.val, fun b ↦ ?_⟩
  obtain ⟨c, hbc, hc⟩ := Finite.exists_le_maximal (p := fun _ ↦ True) (a := b) trivial
  have hm : IsMax c := fun _ h ↦ hc.2 trivial h
  exact (hs.elim (⟨c, hm⟩ : {x : Classes H // IsMax x}) a) ▸
    (show b ≤ (⟨c, hm⟩ : {x : Classes H // IsMax x}).val from hbc)

end FiniteHilbert.Row
