import FiniteHilbert.Length
import FiniteHilbert.OrderIdentify
import FiniteHilbert.FlagRows

/-!
# Isomorphism of unlabelled Hasse diagrams

The input orders here are the actual orders of isomorphism classes.
The triple uses only their cardinality, number of covers and number
of maximal chains. It is independent of the formulas of the table.
-/

open HilbertModality
namespace FiniteHilbert.OrderShape

variable {H K : HF}

noncomputable def chains (H : HF) := Nat.card (Flag (Classes H))

theorem chains_row (r : Row H) : chains H = (r.chainProfile.map Prod.snd).sum :=
  r.chain_total

theorem recover (r : Row H) :
    identify (Length.size H).1 (Length.size H).2 (chains H) = r.orderShape := by
  rw [Length.size_of_row r, chains_row r, identify_row]

theorem invariants (q : Classes H ≃o Classes K) :
    Length.size H = Length.size K ∧ chains H = chains K :=
  ⟨Prod.ext (Nat.card_congr q.toEquiv) (coverCount_congr q), Nat.card_congr (Flag.map q)⟩

/-- Equality of canonical names has an explicit isomorphism as witness. -/
noncomputable def realize (r : Row H) (s : Row K) (e : r.orderShape = s.orderShape) :
    Classes H ≃o Classes K := by
  let f := r.orderIso.trans r.iso
  let g := s.orderIso.trans s.iso
  rw [e] at f
  exact f.symm.trans g

theorem shape_iff (r : Row H) (s : Row K) :
    Nonempty (Classes H ≃o Classes K) ↔ r.orderShape = s.orderShape := by
  refine ⟨fun ⟨q⟩ ↦ ?_, fun e ↦ ⟨realize r s e⟩⟩
  rw [← recover r, ← recover s, (invariants q).1, (invariants q).2]

/-- The numerical converse to invariance, for all nonempty finite strata. -/
theorem criterion (hH : Nonempty (Classes H) ∧ Finite (Classes H))
    (hK : Nonempty (Classes K) ∧ Finite (Classes K)) :
    Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K ∧ chains H = chains K := by
  obtain ⟨r⟩ := (classification_theorem H).1.mp hH
  obtain ⟨s⟩ := (classification_theorem K).1.mp hK
  refine ⟨fun ⟨q⟩ ↦ invariants q, fun ⟨ep,ec⟩ ↦ ?_⟩
  rw [shape_iff r s, ← recover r, ← recover s, ep, ec]

theorem pair_iff (r : Row H) (s : Row K) (h : Length.size H ≠ (9,11)) :
    Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K := by
  refine ⟨fun ⟨q⟩ ↦ (invariants q).1, fun ep ↦ ?_⟩
  rw [shape_iff r s, ← recover r, ← recover s, ← ep]
  exact identify_independent h _ _

end FiniteHilbert.OrderShape
