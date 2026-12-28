import FiniteHilbert.ParameterCounts
import FiniteHilbert.InfiniteDiagrams

/-!
# One-parameter classes with an algebraic boundary

Take the least orbit dimension having infinitely many classes. Every
lower stratum is finite, so a finite extension defines all the classes
below it. At this dimension there are already continuum many classes
requiring one parameter. The dual statement uses the highest infinite
stratum and allows the strict upper set to be empty.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ)

theorem finite_levels {p : ℕ → Prop}
    (hf : {a : Classes H | p (orbitDimension a)}.Finite) :
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧
      ∀ a : Classes H, p (orbitDimension a) → Descent.HasForm L a := by
  apply common_extension k hf
  intro a ha
  have h : (Moduli.stratum H (orbitDimension a)).Finite := by
    apply hf.subset
    intro b hb
    change p (orbitDimension b)
    exact (show orbitDimension b = orbitDimension a from hb).symm ▸
      (show p (orbitDimension a) from ha)
  exact finite_stratum k h a rfl

theorem one_of_infinite_stratum_of_available (hav : Available k 1) {j : ℕ} (he : Nonempty (Moduli.stratum H j ≃ ℂ)) :
    Nonempty (level k H j 1 ≃ ℂ) := by
  have hi := Set.infinite_coe_iff.mp (Infinite.of_injective he.some.symm he.some.symm.injective)
  have hd := Moduli.positive_excess hi (j := j) Set.Subset.rfl
  rw [Moduli.laws_stratum] at hd
  exact stratum_continuum_over k (by decide) hd hav

theorem common_lower_of_available (hav : Available k 1) (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (L : IntermediateField k ℂ) (S U : Set (Classes H)) (b : Classes H),
      FiniteDimensional k L ∧ Nonempty (S ≃ ℂ) ∧ S ⊆ level k H j 1 ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ b ∈ U ∧
      (∀ x ∈ U, Descent.HasForm L x) ∧
      ∀ a ∈ S, Set.Iio a = U ∧ Arrow a b := by
  obtain ⟨j,he,hf⟩ := Moduli.lowest_infinite H
  obtain ⟨L,hL,ha⟩ := finite_levels k (p := fun i ↦ i < j) hf
  obtain ⟨U,hU,h⟩ := Moduli.common_value (one_of_infinite_stratum_of_available k hav he)
    hf.powerset Set.Iio (by
    intro a h
    exact Set.mem_powerset (fun b hb ↦ (dimension_strictMono H hb).trans_eq h.1))
  let S := level k H j 1 ∩ Set.Iio ⁻¹' {U}
  have hs : S ⊆ Moduli.stratum H j := fun _ hx ↦ hx.1.1
  have hu : U.Finite := hf.subset hU
  have hn := Moduli.common_nonempty (S := S) (U := U) h (fun _ ha ↦ ha.2)
  obtain ⟨b,hb,hm⟩ := hu.exists_maximal hn
  refine ⟨j,L,S,U,b,hL,h,Set.inter_subset_left,(Moduli.stratum_antichain H j).subset hs,
    hu,hb,fun x hx ↦ ha x (hU hx),?_⟩
  intro a h'
  have eq : Set.Iio a = U := h'.2
  refine ⟨eq,?_,?_⟩
  · rwa [← eq] at hb
  exact fun c hbc hca ↦ hbc.not_ge (hm (by rwa [← eq]) hbc.le)

theorem common_upper_of_available (hav : Available k 1) (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (L : IntermediateField k ℂ) (S U : Set (Classes H)),
      FiniteDimensional k L ∧ Nonempty (S ≃ ℂ) ∧ S ⊆ level k H j 1 ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ (∀ x ∈ U, Descent.HasForm L x) ∧
      ∀ a ∈ S, Set.Ioi a = U := by
  obtain ⟨j,he,hf⟩ := Moduli.highest_infinite H
  obtain ⟨L,hL,ha⟩ := finite_levels k (p := fun i ↦ j < i) hf
  obtain ⟨U,hU,h⟩ := Moduli.common_value (one_of_infinite_stratum_of_available k hav he)
    hf.powerset Set.Ioi (by
    intro a h
    exact Set.mem_powerset (fun b hb ↦ lt_of_eq_of_lt h.1.symm (dimension_strictMono H hb)))
  exact ⟨j,L,_,U,hL,h,Set.inter_subset_left,
    (Moduli.stratum_antichain H j).subset (fun _ hx ↦ hx.1.1),
    hf.subset hU,fun x hx ↦ ha x (hU hx),fun a h' ↦ h'.2⟩

variable [Countable k]

theorem one_of_infinite_stratum {j : ℕ} (he : Nonempty (Moduli.stratum H j ≃ ℂ)) :
    Nonempty (level k H j 1 ≃ ℂ) :=
  one_of_infinite_stratum_of_available k (available_countable k 1) he

theorem common_lower (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (L : IntermediateField k ℂ) (S U : Set (Classes H)) (b : Classes H),
      FiniteDimensional k L ∧ Nonempty (S ≃ ℂ) ∧ S ⊆ level k H j 1 ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ b ∈ U ∧
      (∀ x ∈ U, Descent.HasForm L x) ∧
      ∀ a ∈ S, Set.Iio a = U ∧ Arrow a b :=
  common_lower_of_available k (available_countable k 1) H

theorem common_upper (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (L : IntermediateField k ℂ) (S U : Set (Classes H)),
      FiniteDimensional k L ∧ Nonempty (S ≃ ℂ) ∧ S ⊆ level k H j 1 ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ (∀ x ∈ U, Descent.HasForm L x) ∧
      ∀ a ∈ S, Set.Ioi a = U :=
  common_upper_of_available k (available_countable k 1) H

end FiniteHilbert.Parameters
