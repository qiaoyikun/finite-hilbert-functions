import FiniteHilbert.FixedClosureCriterion
import FiniteHilbert.FixedOutputChange

/-! A regular member of the target is automatically regular in the source. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open SingularPencil

theorem regular_source (g : Regular (tensor B) first) (hs : system B n ≤ system A n) :
    Regular (tensor A) first := by
  obtain ⟨F,hF,hv⟩ := (regular_member B _).mp g
  exact (regular_member A _).mpr ⟨F,hs hF,hv⟩

theorem regular_target (g : ¬ Singular B) :
    Limit A B ↔ ∀ k ≤ n, n ≤ 2*k → system B k ≤ system A k := by
  refine ⟨fun h k _ _ ↦ h.inclusion k,fun hs ↦ ?_⟩
  obtain ⟨w,hw⟩ := Minors.normalize g
  let P := pull A LinearMap.id w.toLinearMap
  let Q := pull B LinearMap.id w.toLinearMap
  have he (k : ℕ) (hk : k ≤ n) (hn : n ≤ 2*k) : system Q k ≤ system P k := by
    rw [← change_system,← change_system]
    exact Submodule.map_mono (hs k hk hn)
  have hp := regular_source hw (he n le_rfl (by omega))
  exact (change_iff w).mp ((upper_iff hp hw).mpr he)

theorem regular_target_all (g : ¬ Singular B) :
    Limit A B ↔ ∀ k, system B k ≤ system A k :=
  ⟨fun h ↦ h.inclusion,fun h ↦ (regular_target g).mpr (fun k _ _ ↦ h k)⟩

end FiniteHilbert.SymSq.Fixed
