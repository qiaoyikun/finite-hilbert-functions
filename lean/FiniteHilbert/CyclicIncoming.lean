import FiniteHilbert.CyclicUpperSet

/-! Covers entering a cyclic pencil are exactly the corresponding binary covers. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

def liftClass (w : Classes H) : Classes [1,n,2] := (cyclic D hn w).val

theorem lift_mem (w : Classes H) : liftClass D hn w ∈ cyclicSet n := mem_cyclic D hn w

theorem range_lift : Set.range (liftClass D hn) = cyclicSet n := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact lift_mem D hn w
  intro hx
  obtain ⟨v,hv⟩ := (cyclicIso D hn).surjective ⟨x,hx⟩
  exact ⟨v,congrArg (fun a : cyclicSet n ↦ a.val) hv⟩

theorem lift_le {v w : Classes H} : liftClass D hn v ≤ liftClass D hn w ↔ v ≤ w :=
  (insertion D hn).u_le_u_iff

theorem cover {v w : Classes H} : liftClass D hn v ⋖ liftClass D hn w ↔ v ⋖ w := by
  rw [← apply_covBy_apply_iff (cyclicIso D hn)]
  constructor
  · intro h
    exact ⟨h.lt,fun {_} hs ht ↦ h.2 hs ht⟩
  intro h
  refine ⟨h.lt,fun {z} hv hw ↦ ?_⟩
  exact h.2 (c := ⟨z,upper n hv.le (lift_mem D hn v)⟩) hv hw

theorem incoming {v : Classes H} :
    liftClass D hn v ⋖ x ↔ ∃ w, v ⋖ w ∧ x = liftClass D hn w := by
  constructor
  · intro h
    have hs := upper n h.le (lift_mem D hn v)
    rw [← range_lift D hn] at hs
    obtain ⟨w,rfl⟩ := hs
    exact ⟨w,(cover D hn).mp h,rfl⟩
  rintro ⟨_,h,rfl⟩
  exact (cover D hn).mpr h

end FiniteHilbert.Segre.Determinants
