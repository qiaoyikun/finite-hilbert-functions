import FiniteHilbert.SegreTypeConstructible
import FiniteHilbert.SegreTypeSpectrum
import FiniteHilbert.UniformCodeDimension

/-! Dimension and cardinality of a fixed regular Segre type. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

open Parameters

theorem type_dimension (hx : Represents L x) :
    affineDim (code '' typeSet n L) = natDim ((rootsOf L).card - 3) :=
  dimension_of_available (type_constructible hx) fun k _ ↦ type_spectrum k hx

theorem type_self (hx : Represents L x) : x ∈ typeSet n L :=
  ⟨id,Function.injective_id.injOn,by simpa [relabel] using hx⟩

theorem type_singleton (hx : Represents L x) (hs : (rootsOf L).card ≤ 3) :
    typeSet n L = {x} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (type_self hx))
  rintro y ⟨f,hf,hy⟩
  obtain ⟨u,hu⟩ := hx.roots
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨ι,hi⟩ := positions (by omega) hx.properties.1.1 hu
  have hh : BinaryForms.SameBlocks u (f ∘ u) := fun i j ↦
    ⟨fun h ↦ congrArg f h,fun h ↦ hf (tuple_support hu i) (tuple_support hu j) h⟩
  rw [root_support hx.properties.1.1 hu] at hs
  have hm := hi.match_image (hh.images_few hs)
  rw [(on_domain hi hf).2] at hm
  exact ((hx.eq_iff hy).mpr hm).symm

theorem type_continuum (hx : Represents L x) (hs : 4 ≤ (rootsOf L).card) :
    Nonempty (↥(typeSet n L) ≃ ℂ) := by
  apply (type_constructible hx).continuum
  intro hf
  have hh := affineDim_le_zero_of_finite (hf.image code)
  rw [type_dimension hx,natDim_le_natDim] at hh
  omega

theorem type_finite_iff (hx : Represents L x) :
    (typeSet n L).Finite ↔ (rootsOf L).card ≤ 3 := by
  refine ⟨fun h ↦ ?_,fun hs ↦ (type_singleton hx hs).symm ▸ Set.finite_singleton _⟩
  by_contra! hs
  obtain ⟨e⟩ := type_continuum hx hs
  exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr inferInstance) h

end FiniteHilbert.Segre.Determinants
