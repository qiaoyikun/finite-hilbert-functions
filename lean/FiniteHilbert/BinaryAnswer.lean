import FiniteHilbert.BinaryLocal
import Mathlib.Data.Finset.Sort

/-!
# Certified rational witnesses and both directions of comparison
-/

open HilbertModality
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {H : HF} (D : Diagram H d)

def alignments (u v : Fin d → ℚ) : List (List ℚ) :=
  ((solutions u v).image List.ofFn).sort (· ≤ ·)

theorem alignment_mem (u v w : Fin d → ℚ) :
    List.ofFn w ∈ alignments u v ↔ Mobius u w ∧ bag w = bag v := by
  rw [alignments,Finset.mem_sort,Finset.mem_image,← solution_iff (Rat.castHom ℂ)]
  simp [List.ofFn_injective.eq_iff]

theorem alignment_count (u v : Fin d → ℚ) :
    (alignments u v).Nodup ∧ (alignments u v).length =
      Nat.card (identifications (Rat.castHom ℂ) u v) := by
  refine ⟨Finset.sort_nodup _ _,?_⟩
  rw [alignments,Finset.length_sort,Finset.card_image_of_injective _ List.ofFn_injective,
      solutions_card (Rat.castHom ℂ)]

theorem alignments_agree (u v : Fin d → ℚ) :
    (!(alignments u v).isEmpty) = agrees u v := by
  rw [Bool.eq_iff_iff,agrees,decide_eq_true_eq,← Finset.card_pos]
  have he : (alignments u v).length = (solutions u v).card := by
    rw [alignments,Finset.length_sort,Finset.card_image_of_injective _ List.ofFn_injective]
  rw [← he]
  cases alignments u v <;> simp

structure Answer where
  tuples : List (List ℚ)
  sameClass : Bool
  forward : Bool
  backward : Bool
  arrow : Bool
  reverseArrow : Bool
  deriving Repr

def reach (u v : Fin d → ℚ) (same : Bool) :=
  same || (points v).card == 1 || ((points v).card == 2 && sharesLabel u v)

def answer (u v : Fin d → ℚ) : Answer :=
  let ts := alignments u v
  let eq := !ts.isEmpty
  ⟨ts,eq,reach u v eq,reach v u eq,coversStep u v,coversStep v u⟩

noncomputable def Diagram.rat (u : Fin d → ℚ) := D.vertex (Rat.castHom ℂ) u

theorem Diagram.answer_correct (u v : Fin d → ℚ) :
    ((answer u v).sameClass = true ↔ D.rat u = D.rat v) ∧
    ((answer u v).forward = true ↔ D.rat v ≤ D.rat u) ∧
    ((answer u v).backward = true ↔ D.rat u ≤ D.rat v) ∧
    ((answer u v).arrow = true ↔ Arrow (D.rat u) (D.rat v)) ∧
    ((answer u v).reverseArrow = true ↔ Arrow (D.rat v) (D.rat u)) := by
  have he : agrees u v = agrees v u := by
    rw [Bool.eq_iff_iff,D.agrees_iff (Rat.castHom ℂ),D.agrees_iff (Rat.castHom ℂ),eq_comm]
  simp only [answer,alignments_agree]
  refine ⟨D.agrees_iff _ _ _,D.specialises_iff _ _ _,?_,D.coversStep_iff _ _ _,D.coversStep_iff _ _ _⟩
  rw [he]
  exact D.specialises_iff _ _ _

end FiniteHilbert.BinaryForms
