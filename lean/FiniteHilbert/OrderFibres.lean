import FiniteHilbert.OrderRoots
import FiniteHilbert.OrderPole
import FiniteHilbert.OrderExceptions

/-! Counting auxiliary vectors. Every fibre contains at least one image
for each distinct list in the projective stabilizer orbit. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

namespace Auxiliary

variable (R : Auxiliary L u q)

def vectors := R.roots.image (external u)

theorem conjugates_subset (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    {x : ℂ} (hx : x ∈ R.roots) :
    conjugates L (external u x) ⊆ R.vectors := by
  rintro _ ⟨σ,hs,rfl⟩
  obtain ⟨M⟩ := change_of_fixes hL hs
  obtain ⟨hb,hm⟩ := R.stable σ hs M _ hx
  exact Finset.mem_image.mpr ⟨_,hm,M.external_eq hb⟩

theorem fibre (ha : ∀ x ∈ R.roots, x ∉ exceptions u)
    {z : Vec (d+1)} (hz : z ∈ R.vectors) :
    size u ≤ (R.roots.filter fun y ↦ external u y = z).card := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have hs (v : Symmetries u) := R.stable _ (Fixes.refl L ∅) (symmetry v) _ hx
  have hc : (Finset.univ : Finset (Symmetries u)).card = size u := by
    rw [Finset.card_univ,Fintype.card_coe]; rfl
  rw [← hc]
  exact Finset.card_le_card_of_injOn (fun v ↦ (symmetry v).move x)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨(hs v).2,(symmetry v).external_eq (hs v).1⟩)
    (distinct_moves (ha x hx) fun v ↦ (hs v).1).injOn

theorem card (ha : ∀ x ∈ R.roots, x ∉ exceptions u) : R.vectors.card ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ (size_pos u)
  calc
    size u * R.vectors.card = ∑ _ ∈ R.vectors, size u := by
      rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ R.vectors, (R.roots.filter fun y ↦ external u y = z).card :=
      Finset.sum_le_sum fun _ hz ↦ R.fibre ha hz
    _ ≤ R.roots.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _
    _ ≤ size u * q := R.bound

end Auxiliary

end FiniteHilbert.BinaryForms.Ordered
