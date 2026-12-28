import FiniteHilbert.BinaryDegree

/-!
# The ternary relation on the two-point classes

For distinct valid indices i, a, b the number of simultaneous upper
covers is zero, one, or infinite according as i+a+b exceeds, equals or
is less than d. This comparison uses only the order and holds in
every intermediate diagram over a subfield.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)

def triple {α : Type*} [PartialOrder α] (x y z : α) : Set α :=
  {w | Arrow w x ∧ Arrow w y ∧ Arrow w z}

theorem triple_congr {α β : Type*} [PartialOrder α] [PartialOrder β] (q : α ≃o β) (x y z : α) :
    (triple x y z).encard = (triple (q x) (q y) (q z)).encard :=
  Set.encard_congr (q.toEquiv.subtypeEquiv fun _ ↦
    and_congr (apply_covBy_apply_iff q).symm
      (and_congr (apply_covBy_apply_iff q).symm (apply_covBy_apply_iff q).symm))

theorem labels_triple (hi : Valid d i) (ha : Valid d a) (hb : Valid d b) :
    Labels d {i,a,b} := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

def tripleEquiv (hi : Valid d i) (ha : Valid d a) (hb : Valid d b) :
    ↥(triple (atom h hi) (atom h ha) (atom h hb)) ≃ ↥(sources D {i,a,b} ∩ S) :=
  restrictEquiv (p := fun x ↦ x ∈ sources D {i,a,b})
    (q := fun x ↦ Arrow x (atom h hi) ∧ Arrow x (atom h ha) ∧ Arrow x (atom h hb)) fun x ↦ by
      have hd : 0 < d := by unfold Valid at hi; omega
      dsimp only
      rw [D.induced_arrow hd h.split,D.induced_arrow hd h.split,D.induced_arrow hd h.split,
        arrows_iff D (labels_triple hi ha hb) (by simp)]
      simp [atom]

def colour (d n : ℕ) : ℕ∞ := if n ≤ d then if n = d then 1 else ⊤ else 0

theorem triple_size (hi : Valid d i) (ha : Valid d a) (hb : Valid d b)
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    (triple (atom h hi) (atom h ha) (atom h hb)).encard = colour d (i+a+b) := by
  rw [Set.encard_congr (tripleEquiv h hi ha hb),size D h (labels_triple hi ha hb)]
  have hm : i ∉ ({a,b} : Finset ℕ) := by simp [hia,hib]
  simp only [capacity,demand,Finset.card_insert_of_notMem hm,Finset.card_pair hab,
    Finset.sum_insert hm,Finset.sum_pair hab,colour]
  split_ifs <;> first | rfl | omega

end FiniteHilbert.BinaryForms.Common
