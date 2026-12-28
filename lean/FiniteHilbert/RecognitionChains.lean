import FiniteHilbert.RecognitionSharp

/-!
# Ambiguity beyond one-vertex diagrams

Even the full order and one of the two intrinsic dimensions at the
bottom can agree for different functions. The examples are chains.
-/

noncomputable section
open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

open Datum

def Ambiguous (S : Set Datum) : Prop :=
  ∃ H K : HF, H ≠ K ∧ ∃ a : Classes H, ∃ b : Classes K,
    Finite (Classes H) ∧ Finite (Classes K) ∧ 2 ≤ Nat.card (Classes H) ∧
    Nonempty (Classes H ≃o Classes K) ∧ ClosedOrbit a ∧ ClosedOrbit b ∧
    ∀ u ∈ S, value a u = value b u

private theorem witness {K : HF} {S : Set Datum} (r : Row H) (s : Row K) (hne : H ≠ K)
    (hc : 2 ≤ r.numbers.1) (ho : r.diagram.V ≃o s.diagram.V)
    (he : ∀ u ∈ S, rowValue r u = rowValue s u) : Ambiguous S := by
  refine ⟨H,K,hne,r.smallestClass,s.smallestClass,
    ((classification_theorem H).1.mpr ⟨r⟩).2,((classification_theorem K).1.mpr ⟨s⟩).2,
    r.counts.vertices.symm ▸ hc,⟨(r.iso.symm.trans ho).trans s.iso⟩,
    (r.closed_iff _).mpr rfl,(s.closed_iff _).mpr rfl,?_⟩
  intro u hu
  rw [value_eq,value_eq,he u hu]

/-- Two two-vertex chains at length five. -/
theorem same_length : Ambiguous {vertices,covers,length} := by
  apply witness (.f2 2 2 le_rfl (by decide)) (.f4zero 1 le_rfl) (by decide)
    le_rfl (OrderIso.refl _)
  intro u hu
  rcases hu with rfl | rfl | rfl <;> rfl

/-- Two chains of three agree even in presentation and automorphism
dimensions at the closed class. -/
theorem same_aut : Ambiguous {vertices,covers,aut,presentation} := by
  apply witness (.f2 3 1 (by decide) le_rfl) (.f4zero 2 (by decide)) (by decide)
    (by decide) (OrderIso.refl _)
  intro u hu
  rcases hu with rfl | rfl | rfl | rfl <;> rfl

/-- The smallest law orbit has dimension 120 on both chains. -/
theorem same_law : Ambiguous {vertices,covers,law} := by
  apply witness (.f2 4 8 (by decide) (by decide)) (.f3 4 (by decide)) (by decide)
    (by decide) (OrderIso.refl _)
  intro u hu
  rcases hu with rfl | rfl | rfl <;> rfl

end FiniteHilbert.Recognition
