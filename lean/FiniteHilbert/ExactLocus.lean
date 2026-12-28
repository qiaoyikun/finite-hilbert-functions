import FiniteHilbert.ExactSources
import FiniteHilbert.CommonRanks

/-!
# The constructible family of classes with prescribed outgoing arrows
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}
open Presentation Parameters Descent
variable {H G : HF} (D : Diagram H d) {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable {x y : Classes H}

open Moduli Marked

theorem valid_sizes (hs : 3 ≤ distinct u) : Common.Labels d (sizes u) := by
  have hd : 0 < d := by have := distinct_le u; omega
  have hn : ¬ Constant u := fun e ↦ by have := (constant_iff hd).mp e; omega
  intro i hi
  obtain ⟨j,rfl⟩ := mem_sizes.mp hi
  exact minor_bounds hn j

def outside (d : ℕ) (J : Finset ℕ) := Finset.Icc 1 (d/2) \ J

theorem outside_valid {j : ℕ} (hj : j ∈ outside d J) : Valid d j :=
  Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1

theorem as_inter (J : Finset ℕ) :
    sources D J = Common.sources D J ∩
      {a | ∀ j : ↥(outside d J), ¬ Arrow a (D.twoPoint j.val)} := by
  ext a
  obtain ⟨u,rfl⟩ := D.onto a
  rw [map_mem,Set.mem_inter_iff,Common.map_mem]
  constructor
  · rintro ⟨hs,rfl⟩
    refine ⟨⟨hs,fun _ h ↦ h⟩,fun j h ↦ (Finset.mem_sdiff.mp j.property).2 ?_⟩
    exact ((Common.arrow_iff D (outside_valid j.property)).mp h).2
  rintro ⟨⟨hs,hj⟩,h⟩
  refine ⟨hs,Finset.Subset.antisymm ?_ hj⟩
  intro j hju
  have hv := valid_sizes hs j hju
  by_contra hn
  have hm : j ∈ outside d J := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hv,hn⟩
  exact h ⟨j,hm⟩ ((Common.arrow_iff D hv).mpr ⟨hs,hju⟩)

theorem constructible (hv : Common.Labels d J) : Constructible (sources D J) := by
  rw [as_inter]
  apply (Common.constructible D hv).inter
  apply Constructible.all (P := fun a (j : ↥(outside d J)) ↦ ¬ Arrow a (D.twoPoint j.val))
  intro j
  have h := (constructible_closed (H := H) isClosed_univ).diff
    (constructible_sources (D.twoPoint j.val))
  simpa [Set.diff_eq,Set.compl_setOf] using h

variable {D} (hD : Equivariant D)
include hD

theorem fixed (k : Subfield ℂ) (J : Finset ℕ) : FixedFamily k ∅ (sources D J) := by
  rintro σ _ _ ⟨u,rfl,hs,hj⟩
  rw [hD,map_mem]
  have h : SameBlocks u (σ ∘ u) := fun i j ↦ (σ.injective.eq_iff).symm
  rw [← h.profile.1,← h.profile.sizes_eq]
  exact ⟨hs,hj⟩

end FiniteHilbert.BinaryForms.Exact
