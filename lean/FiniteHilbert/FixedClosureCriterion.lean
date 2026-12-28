import FiniteHilbert.FixedMinorLimit
import FiniteHilbert.FixedTransfer
import FiniteHilbert.OrderedMinorSystems

/-! An exact Zariski-closure criterion for ordered regular pencils. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

theorem limit_iff_dominance (ha : Has A L) (hb : Has B M) :
    Limit A B ↔ Dominates L M := by
  refine ⟨fun h t j ↦ ?_,of_dominance ha hb⟩
  obtain ⟨a,hl⟩ := ha
  obtain ⟨b,hm⟩ := hb
  rw [hl.eqn,hm.eqn]
  exact nullity_anti b a (fun k _ ↦ h.inclusion k) t j

theorem limit_iff_path (ha : Has A L) (hb : Has B M) :
    Limit A B ↔ ∃ k, Deformation.Path L M k := by
  rw [Deformation.path_iff ha.valid hb.valid,limit_iff_dominance ha hb]
  exact (and_iff_right (ha.size_eq.trans hb.size_eq.symm)).symm

theorem limit_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    Limit A B ↔ ∀ k ≤ n, system B k ≤ system A k := by
  refine ⟨fun e k _ ↦ e.inclusion k,fun he ↦ ?_⟩
  obtain ⟨L,hl⟩ := Segre.record (op h)
  obtain ⟨M,hm⟩ := Segre.record (op g)
  refine of_dominance (L := L) (M := M) ⟨h,hl⟩ ⟨g,hm⟩ (fun t j ↦ ?_)
  rw [hl.eqn,hm.eqn]
  exact nullity_anti g h he t j

theorem upper_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    Limit A B ↔ ∀ k ≤ n, n ≤ 2*k → system B k ≤ system A k :=
  (limit_iff h g).trans (ordered_upper g h).symm

end FiniteHilbert.SymSq.Fixed
