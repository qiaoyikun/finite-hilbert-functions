import FiniteHilbert.CommonCounts
import FiniteHilbert.ProfileRanks
import FiniteHilbert.MarkedSources

/-! The complete spectrum of simultaneous incoming families,
including the empty constraint on the three-dimensional stratum. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}

open Moduli Marked
variable {D} (hD : Equivariant D)

theorem as_inter (D : Diagram H d) (hv : Labels d J) :
    sources D J = Moduli.stratum H (3 + offset H) ∩
      {a | ∀ j : ↥J, Arrow a (D.twoPoint j.val)} := by
  ext a
  obtain ⟨u,rfl⟩ := D.onto a
  rw [map_mem,Set.mem_inter_iff]
  have h : D.map u ∈ Moduli.stratum H (3 + offset H) ↔ 3 ≤ distinct u := by
    change orbitDimension (D.map u) = _ ↔ _
    rw [orbit_shift,D.dim]
    omega
  rw [h]
  exact ⟨fun h ↦ ⟨h.1,fun j ↦ (arrow_iff D (hv j j.property)).mpr ⟨h.1,h.2 j.property⟩⟩,
    fun h ↦ ⟨h.1,fun j hj ↦ ((arrow_iff D (hv j hj)).mp (h.2 ⟨j,hj⟩)).2⟩⟩

theorem constructible (D : Diagram H d) (hv : Labels d J) :
    Moduli.Constructible (sources D J) := by
  rw [as_inter D hv]
  exact (constructible_stratum _ _).inter
    (Constructible.all (P := fun a (j : ↥J) ↦ Arrow a (D.twoPoint j.val))
      fun j ↦ constructible_sources _)

include hD

theorem fixed (k : Subfield ℂ) (hv : Labels d J) : FixedFamily k ∅ (sources D J) := by
  rw [as_inter D hv]
  exact fun σ hσ a ha ↦ ⟨fixed_stratum k _ _ σ hσ a ha.1,
    fun j ↦ fixed_sources hD k j.val σ hσ a (ha.2 j)⟩

theorem spectrum (k : Subfield ℂ) (hv : Labels d J) (hw : demand J ≤ d)
    (hs : 3 ≤ capacity d J) :
    (∃ a ∈ sources D J, count k a = r) ↔ r ≤ capacity d J - 3 ∧ Available k r := by
  constructor
  · rintro ⟨_,⟨u,rfl,hu,hj⟩,rfl⟩
    have hd : 0 < d := by have := distinct_le u; omega
    exact ⟨(count_support_le hD k hd u).trans (Nat.sub_le_sub_right (support_le hj).2 _),
      count_available k _⟩
  rintro ⟨hr,ha⟩
  obtain ⟨u,he,hu⟩ := max_support D hv hw hs
  obtain ⟨v,hv,ht⟩ := profile_rank hD k (u := u) (by omega) (by omega) ha
  exact ⟨_,profile_subset D hu ⟨v,hv,rfl⟩,ht⟩

theorem dimension_iff (hv : Labels d J) (hw : demand J ≤ d) (hs : 3 ≤ capacity d J) (r : ℕ) :
    natDim r ≤ affineDim (code '' sources D J) ↔ r ≤ capacity d J - 3 := by
  letI := prime_countable
  rw [(fixed hD ⊥ hv).code_dimension (constructible D hv)]
  exact (spectrum hD ⊥ hv hw hs).trans (and_iff_left (available_countable _ _))

theorem dimension (hv : Labels d J) (hw : demand J ≤ d) (hs : 3 ≤ capacity d J) :
    affineDim (code '' sources D J) = natDim (capacity d J - 3) := by
  obtain ⟨a,ha⟩ := (nonempty D hv).mpr ⟨hw,hs⟩
  obtain ⟨r,hr⟩ := Fibers.affine_nat (S := code '' sources D J) ⟨_,a,ha,rfl⟩
  have h₁ := (dimension_iff hD hv hw hs r).mp hr.ge
  have h₂ := natDim_le_natDim.mp (((dimension_iff hD hv hw hs _).mpr le_rfl).trans_eq hr)
  exact hr.trans (congrArg natDim (le_antisymm h₁ h₂))

end FiniteHilbert.BinaryForms.Common
