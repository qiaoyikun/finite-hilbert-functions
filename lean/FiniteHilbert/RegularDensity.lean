import FiniteHilbert.RegularAway
import FiniteHilbert.RegularDirection
import FiniteHilbert.DiagonalClasses

/-! A scalar diagonal pencil gives a direction avoiding any finite list of bad slopes. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}

theorem away_direction (S : Finset ℂ) (B : Projection m 2) :
    ∃ D : Projection m 2, ∀ᶠ t : ℂ in cofinite, RegularAway S (B - t • D) := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset S
  let u : Vec m := fun _ ↦ a
  have hd : RegularAway S (Diagonal.pencil u) := by
    rw [regularAway_iff (Diagonal.has u),Diagonal.support]
    rintro t ht he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ha ht
  refine ⟨Diagonal.pencil u,(regular_direction B hd.1).and ?_⟩
  exact (eventually_all_finset S).mpr fun t ht ↦ regular_direction B (hd.2 t ht)

theorem regularAway_induction (S : Finset ℂ) (P : Projection m 2 → Prop)
    (h : ∀ B, RegularAway S B → P B)
    (hc : ∀ F : ℂ → Projection m 2, Arc F → (∀ᶠ t in cofinite, P (F t)) → P (F 0))
    (B : Projection m 2) : P B := by
  obtain ⟨D,hd⟩ := away_direction S B
  simpa only [zero_smul,sub_zero] using hc _ (line_arc B D) (hd.mono fun t ht ↦ h _ ht)

end FiniteHilbert.Segre.Compression
