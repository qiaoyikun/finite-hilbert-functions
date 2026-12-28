import FiniteHilbert.QuarticParameter
import FiniteHilbert.QuarticSpecializations

/-!
# A complete order isomorphism for H = (1,2,3,4,1)

All comparisons have been proved in the unmarked specialization
order. Separation of the parameters follows by antisymmetry.
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex

theorem only_pure {v : Vertex} (h : v.algebra ≤ Vertex.pure.algebra) :
    v = Vertex.pure := by
  rcases (null_iff v).mp (null_below h ((null_iff _).mpr (.inl rfl))) with h'|rfl
  · exact h'
  have hm := pure_test h
  norm_num [Q.minor,Q.swap,Vertex.form,normal] at hm

theorem below_double {v : Vertex} (h : v.algebra ≤ double.algebra) :
    v = Vertex.pure ∨ v = double := by
  have hs := double_test h
  cases v with
  | pure => exact Or.inl rfl
  | double => exact Or.inr rfl
  | triple => norm_num [Q.squareTest,Q.swap,Vertex.form,normal] at hs
  | regular t =>
    have he : (Q.regular t).e = 0 := by
      cases t with
      | none => rfl
      | some t => simp only [Q.regular]; split <;> rfl
    norm_num [Q.squareTest,Q.swap,Vertex.form,regular_d,he] at hs

theorem order_iff {v w : Vertex} : v.algebra ≤ w.algebra ↔ Below v w := by
  refine ⟨fun h ↦ ?_,Below.le⟩
  cases w with
  | pure => exact Or.inl (only_pure h)
  | triple =>
    rcases (null_iff v).mp (null_below h ((null_iff _).mpr (.inr rfl))) with hv|hv
    · exact Or.inr (Or.inl hv)
    exact Or.inl hv
  | double =>
    rcases below_double h with hv|hv
    · exact Or.inr (Or.inl hv)
    exact Or.inl hv
  | regular t =>
    cases v with
    | pure => exact Or.inr (Or.inl rfl)
    | triple => exact Or.inr (Or.inr (Or.inl ⟨rfl,t,rfl⟩))
    | double => exact Or.inr (Or.inr (Or.inr ⟨rfl,congrArg regular (aligned_double h)⟩))
    | regular s => exact Or.inl (congrArg regular (aligned_regular h))

theorem Below.antisymm {v w : Vertex} (h : Below v w) (h' : Below w v) : v = w := by
  rcases h with h|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (only_pure h'.le).symm
  · simp [Below] at h'
  simp [Below] at h'

theorem algebra_injective : Function.Injective Vertex.algebra :=
  fun _ _ h ↦ (order_iff.mp h.le).antisymm (order_iff.mp h.ge)

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h k := order_iff.mp (h.le.trans k.le)
  le_antisymm _ _ h k := h.antisymm k

def diagram : Vertex ≃o Classes H :=
  ⟨Equiv.ofBijective Vertex.algebra ⟨algebra_injective,algebra_surjective⟩,order_iff⟩

theorem diagram_has (v : Vertex) : Has (diagram v).out.val v.form := v.has

end FiniteHilbert.TerminalQuartic
