import FiniteHilbert.ExactLocus
import FiniteHilbert.ExactMaximum

/-!
# Dimension and parameter spectrum with all outgoing arrows specified

The maximum number of support points is attained on a single
multiplicity profile. This profile alone realizes every available rank.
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

theorem maximum (hb : 3 ≤ best d r) :
    ∃ u : Vec d, D.map u ∈ sources D r.toFinset ∧ distinct u = best d r := by
  obtain ⟨u,hu,hj⟩ := fits_iff.mp ((best_iff (by omega)).mp (le_refl (best d r)))
  have ht := (best_iff (n := distinct u) (by omega)).mpr (fits_iff.mpr ⟨u,le_rfl,hj⟩)
  exact ⟨u,(map_mem D).mpr ⟨hb.trans hu,hj⟩,le_antisymm ht hu⟩

variable {D} (hD : Marked.Equivariant D)
include hD

theorem spectrum (k : Subfield ℂ) (hb : 3 ≤ best d r) :
    (∃ a ∈ sources D r.toFinset, count k a = n) ↔ n ≤ best d r - 3 ∧ Available k n := by
  constructor
  · rintro ⟨_,⟨u,rfl,hu,hj⟩,rfl⟩
    have hd : 0 < d := by have := distinct_le u; omega
    have hl := (best_iff (n := distinct u) (by omega)).mpr (fits_iff.mpr ⟨u,le_rfl,hj⟩)
    exact ⟨(count_support_le hD k hd u).trans (Nat.sub_le_sub_right hl _), count_available k _⟩
  rintro ⟨hr,ha⟩
  obtain ⟨u,hu,he⟩ := maximum D hb
  obtain ⟨hs,hj⟩ := (map_mem D).mp hu
  obtain ⟨v,hv,ht⟩ := profile_rank hD k hs (by rwa [he]) ha
  exact ⟨_,⟨v,rfl,by rw [← hv.1]; exact hs,hv.sizes_eq.symm.trans hj⟩,ht⟩

theorem dimension_iff (hb : 3 ≤ best d r) (n : ℕ) :
    natDim n ≤ affineDim (Parameters.code '' sources D r.toFinset) ↔ n ≤ best d r - 3 := by
  letI := prime_countable
  obtain ⟨u,hu,_⟩ := maximum D hb
  obtain ⟨hs,hj⟩ := (map_mem D).mp hu
  have hv : Common.Labels d r.toFinset := hj ▸ valid_sizes hs
  rw [(fixed hD ⊥ _).code_dimension (constructible D hv)]
  exact (spectrum hD ⊥ hb).trans (and_iff_left (available_countable _ _))

theorem dimension (hb : 3 ≤ best d r) :
    affineDim (Parameters.code '' sources D r.toFinset) = natDim (best d r - 3) := by
  obtain ⟨u,hu,_⟩ := maximum D hb
  obtain ⟨n,hn⟩ := Fibers.affine_nat (S := Parameters.code '' sources D r.toFinset)
    ⟨_,_,hu,rfl⟩
  have h₁ := (dimension_iff hD hb n).mp hn.ge
  have h₂ := natDim_le_natDim.mp (((dimension_iff hD hb _).mpr le_rfl).trans_eq hn)
  exact hn.trans (congrArg natDim (le_antisymm h₁ h₂))

end FiniteHilbert.BinaryForms.Exact
