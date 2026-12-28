import FiniteHilbert.BinaryChildren
import FiniteHilbert.ExtremeStrata

/-!
# Cardinalities of the binary strata

The middle stratum has floor(d/2) elements. All continuous
parameters occur in the top stratum.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms.Diagram

variable {H : HF} {d : ℕ} (D : Diagram H d)

theorem one_set (hd : 0 < d) : levelSet H 1 = {D.one} := by
  ext a
  obtain ⟨u,rfl⟩ := D.onto a
  change fiberDimension (D.map u) = 1 ↔ D.map u = D.one
  rw [D.dim,D.one_iff hd]
  omega

theorem two_set : levelSet H 2 = D.twoPoint '' Set.Icc 1 (d/2) := by
  ext a
  obtain ⟨u,rfl⟩ := D.onto a
  change fiberDimension (D.map u) = 2 ↔ _
  rw [D.dim]
  constructor
  · intro he
    have hd := distinct_le u
    let i : Fin d := ⟨0,by omega⟩
    have hk : minor u i ∈ sizes u := mem_sizes.mpr ⟨i,rfl⟩
    have hv : Valid d (minor u i) := lower_labels (u := u) (by omega) hk
    exact ⟨_,hv,((D.two_iff hv u).mpr ⟨by omega,hk⟩).symm⟩
  rintro ⟨k,hk,he⟩
  rw [((D.two_iff hk u).mp he.symm).1]
  rfl

include D in
theorem two_count : (levelSet H 2).Finite ∧ (levelSet H 2).ncard = d / 2 := by
  rw [D.two_set,Set.ncard_image_of_injOn D.two_inj]
  exact ⟨(Set.finite_Icc _ _).image _,by rw [← Finset.coe_Icc]; simp [-Finset.coe_Icc,Nat.card_Icc]⟩

include D in
theorem top_iff (hd : 3 ≤ d) (x : Classes H) :
    IsMax x ↔ x ∈ levelSet H 3 := by
  obtain ⟨u,rfl⟩ := D.onto x
  change IsMax (D.map u) ↔ fiberDimension (D.map u) = 3
  rw [D.maximal,D.dim,min_eq_left hd]

include D in
theorem top_continuum (hd : 3 ≤ d) [Infinite (Classes H)] :
    Nonempty (levelSet H 3 ≃ ℂ) := by
  have hf : (levelSet H 1 ∪ levelSet H 2).Finite := by
    rw [D.one_set (by omega)]
    exact (Set.finite_singleton _).union D.two_count.1
  obtain ⟨j,⟨e⟩,_⟩ := Moduli.highest_infinite H
  have hi : (Moduli.stratum H j).Infinite := by
    rw [Set.infinite_coe_iff.symm]
    exact Infinite.of_injective e.symm e.symm.injective
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬Moduli.stratum H j ⊆
      levelSet H 1 ∪ levelSet H 2 from fun h ↦ hi (hf.subset h))
  have hx₃ : fiberDimension x = 3 := by
    obtain ⟨u,rfl⟩ := D.onto x
    change ¬(fiberDimension (D.map u) = 1 ∨ fiberDimension (D.map u) = 2) at hx'
    rw [D.dim] at hx' ⊢
    have := distinct_pos (by omega : 0 < d) u
    omega
  apply Moduli.continuum_of_subset (T := Moduli.stratum H j) _ ⟨e⟩
  intro y hy
  have he : orbitDimension y = orbitDimension x := (show orbitDimension y = j from hy).trans
    (show orbitDimension x = j from hx).symm
  rw [orbit_shift,orbit_shift] at he
  exact (Nat.add_right_cancel he).trans hx₃

end FiniteHilbert.BinaryForms.Diagram
