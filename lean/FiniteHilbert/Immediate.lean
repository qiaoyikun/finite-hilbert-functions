import FiniteHilbert.Specialization
import FiniteHilbert.OrderCounts
import FiniteHilbert.Classes

/-!
# Covers in the ambient space of products

The intermediate tensor in `Immediate` has no Hilbert function,
associativity or commutativity hypothesis.
-/

open HilbertModality
namespace FiniteHilbert

variable {d : ℕ} {H : HF}

def Immediate (a b : Law d) : Prop :=
  Degenerates a b ∧ b ∉ lawOrbit a ∧
    ∀ c : Law d, Degenerates a c → Degenerates c b → c ∈ lawOrbit b ∨ c ∈ lawOrbit a

theorem ofLaw_arrow_iff (a b : Locus H) :
    Arrow (ofLaw a) (ofLaw b) ↔ Immediate a.val b.val := by
  rw [Arrow,covBy_iff_lt_and_eq_or_eq,lt_iff_le_and_ne,ne_comm,
    ofLaw_le_iff,Ne,ofLaw_eq_iff,and_assoc,Immediate]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    intro c hac hcb
    let w : Locus H := ⟨c,intermediate_in_locus a.property b.property hac hcb⟩
    exact (h (ofLaw w) ((ofLaw_le_iff w b).mpr hcb) ((ofLaw_le_iff a w).mpr hac)).imp
      (fun e ↦ (ofLaw_eq_iff b w).mp e.symm) (fun e ↦ (ofLaw_eq_iff a w).mp e.symm)
  intro h
  intro x
  obtain ⟨w,rfl⟩ := ofLaw_surjective H x
  intro hb ha
  exact (h _ ((ofLaw_le_iff a w).mp ha) ((ofLaw_le_iff w b).mp hb)).imp
    (fun e ↦ ((ofLaw_eq_iff b w).mpr e).symm) (fun e ↦ ((ofLaw_eq_iff a w).mpr e).symm)

theorem arrow_iff_immediate (a b : Classes H) :
    Arrow a b ↔ Immediate (rep a).val (rep b).val := by
  simpa only [ofLaw_rep] using ofLaw_arrow_iff (rep a) (rep b)

end FiniteHilbert
