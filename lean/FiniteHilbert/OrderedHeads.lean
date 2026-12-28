import FiniteHilbert.OrderedSlots
import Mathlib.Tactic.FinCases

/-! Choose the heads twice, in disjoint sets of marked classes. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

def Apart (e f : Layout B q r) := ∀ a b, e (.inl a) ≠ f (.inl b)

theorem apart_layout (e : Layout B q r) (hq : q = 1 ∨ q = 2) (hr : 0 < r) :
    ∃ f, Apart e f := by
  let j : Fin r := ⟨0,hr⟩
  rcases hq with rfl|rfl
  · refine ⟨(Equiv.swap (.inl 0) (.inr (.inl j))).trans e,?_⟩
    intro a b
    fin_cases b
    simp [Equiv.swap_apply_def]
  refine ⟨((Equiv.swap (.inl 0) (.inr (.inl j))).trans
    (Equiv.swap (.inl 1) (.inr (.inr j)))).trans e,?_⟩
  intro a b
  fin_cases b <;> simp [Equiv.swap_apply_def]

variable (h : Family L u B)

theorem different_heads {e f : Layout B q r} (ha : Apart e f)
    (hv : v ∈ lists u (invariant u)) (hw : w ∈ lists u (invariant u)) (a b : Fin q) :
    v (h.representative (e (.inl a))) ≠ w (h.representative (f (.inl b))) := by
  intro he
  obtain ⟨π,hπ⟩ := mem_reorderings.mp (mem_lists.mp hv).1
  obtain ⟨τ,hτ⟩ := mem_reorderings.mp (mem_lists.mp hw).1
  have hp : u ∘ π ∈ images u := invariant_eq.mp (hπ ▸ (mem_lists.mp hv).2.symm)
  have ht : u ∘ τ ∈ images u := invariant_eq.mp (hτ ▸ (mem_lists.mp hw).2.symm)
  rw [hπ,hτ] at he
  apply ha a b
  apply Subtype.ext
  rw [← h.chosen,← h.chosen]
  exact (Marked.vector_match π hp _).trans ((Marked.same_point he).trans
    (Marked.vector_match τ ht _).symm)

end FiniteHilbert.BinaryForms.Ordered
