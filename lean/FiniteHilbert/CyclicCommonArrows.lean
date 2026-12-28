import FiniteHilbert.CyclicLiftLabels
import FiniteHilbert.CommonSources

/-! All simultaneous incoming arrows are detected in the binary diagram. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)
open BinaryForms.Common
variable {J : Finset ℕ}

def shared (n : ℕ) (J : Finset ℕ) : Set (Classes [1,n,2]) :=
  {x | ∀ j ∈ J, ∃ (hp : 0 < j) (hl : j < n), Arrow x (cyclicPair hp hl)}

theorem shared_iff (hv : Labels n J) :
    x ∈ shared n J ↔ ∀ j ∈ J, Arrow x (liftClass D hn (D.twoPoint j)) := by
  constructor
  · intro h j hj
    obtain ⟨hp,hl,ha⟩ := h j hj
    rwa [lift_pair D hn hp hl]
  intro h j hj
  obtain ⟨hp,hl⟩ := hv j hj
  have hlt : j < n := by omega
  exact ⟨hp,hlt,by rw [← lift_pair D hn]; exact h j hj⟩

theorem shared_eq (hv : Labels n J) (hne : J.Nonempty) :
    shared n J = liftClass D hn '' BinaryForms.Common.sources D J := by
  ext x
  rw [shared_iff D hn hv]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := hne
    obtain ⟨v,_,rfl⟩ := (incoming D hn).mp (h j hj)
    exact ⟨v,(arrows_iff D hv ⟨j,hj⟩).mpr fun i hi ↦ (cover D hn).mp (h i hi),rfl⟩
  rintro ⟨v,hs,rfl⟩ j hj
  exact (cover D hn).mpr ((arrows_iff D hv hne).mp hs j hj)

end FiniteHilbert.Segre.Determinants
