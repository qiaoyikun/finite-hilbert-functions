import FiniteHilbert.ExtensionOrder
import FiniteHilbert.ScalarOutputLimit
import FiniteHilbert.KroneckerIndexSet

/-! Place the one dependent residual below every independent extension. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {u : Classes [1,r,2]}
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

theorem dependent_lt (h : Extends L u x) (hy : y ∈ dependentSet n L r) : y < x := by
  have hn := Set.disjoint_left.mp (index_disjoint n L r) (show x ∈
    extendSet n L (SingularPencil.locus r)ᶜ from ⟨u,h.regular,h⟩)
  refine lt_of_le_of_ne ?_ (fun he ↦ hn (he ▸ hy))
  rw [← Moduli.specializes_iff,specializes_iff_mem_closure,← h.singleton]
  have hk := (dependent_nonempty.mp ⟨y,hy⟩).2
  obtain ⟨H,hu,g⟩ := h
  obtain ⟨a,ha,hs⟩ := scalar_pull g.regular
  obtain ⟨z,hz⟩ := (presents_iff (L := L) (n := n) (H := pull H LinearMap.id a)).mpr
    ⟨g.size,ha,.inl hk⟩
  rw [dependent_unique n L r hy (show z ∈ dependentSet n L r from ⟨_,hz,hs⟩)]
  exact hz.limit (Set.singleton_subset_iff.mpr (mt (SingularPencil.in_locus hu).mp g.regular))
    (changes_subset (Set.mem_singleton u) hu ⟨LinearMap.id,a,rfl⟩)

theorem dependent_le (hx : x ∈ indexSet n L r) (hy : y ∈ dependentSet n L r) : y ≤ x := by
  rw [index_union] at hx
  rcases hx with ⟨u,_,h⟩ | hx
  · exact (dependent_lt h hy).le
  exact (dependent_unique n L r hy hx).le

end FiniteHilbert.Segre.Kronecker
