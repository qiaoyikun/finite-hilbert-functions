import FiniteHilbert.FlagPaths
import FiniteHilbert.FiniteFibres
import FiniteHilbert.ConstructibleClasses

/-!
# The cardinality of all maximal chains

In an infinite poset in which each maximal chain is finite, there are
exactly as many maximal chains as vertices. Orbit dimension supplies a
uniform bound on the size of each chain of algebras.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Flags

variable {P : Type*} [PartialOrder P]

theorem card_flags [Infinite P] (h : ∀ s : Flag P, (s : Set P).Finite) :
    #(Flag P) = #P := by
  apply le_antisymm
  · let g : Flag P → Finset P := fun s ↦ (h s).toFinset
    have hg : Function.Injective g := by
      intro s t he
      apply Flag.ext
      simpa only [g,Set.Finite.coe_toFinset] using congrArg (fun u : Finset P ↦ (u : Set P)) he
    exact (mk_le_of_injective hg).trans_eq (mk_finset_of_infinite P)
  choose f hf using Flag.exists_mem (α := P)
  have hi (s : Flag P) : (f ⁻¹' {s}).Finite := by
    refine (h s).subset fun x hx ↦ ?_
    exact (show f x = s from hx) ▸ hf x
  letI := infinite_of_finite_fibres hi
  have hm := mk_le_mk_mul_of_mk_preimage_le (c := ℵ₀) f (fun s ↦ (hi s).lt_aleph0.le)
  rwa [mk_mul_aleph0_eq] at hm

variable {H : HF}

theorem dimension_injective (s : Flag (Classes H)) :
    Set.InjOn orbitDimension (s : Set (Classes H)) := by
  intro x hx y hy he
  rcases s.le_or_le hx hy with h|h
  · exact h.eq_or_lt.resolve_right fun hl ↦ (dimension_strictMono H hl).ne he
  exact (h.eq_or_lt.resolve_right fun hl ↦ (dimension_strictMono H hl).ne he.symm).symm

theorem finite (s : Flag (Classes H)) : (s : Set (Classes H)).Finite :=
  Set.Finite.of_injOn (fun a _ ↦ Set.mem_range_self a) (dimension_injective s)
    (Moduli.dimensions_finite H)

theorem size_bound (s : Flag (Classes H)) :
    (s : Set (Classes H)).ncard ≤ (Set.range (orbitDimension (H := H))).ncard := by
  rw [← Set.ncard_image_of_injOn (dimension_injective s)]
  exact Set.ncard_le_ncard (Set.image_subset_range _ _) (Moduli.dimensions_finite H)

theorem flags_continuum (hi : Infinite (Classes H)) : Nonempty (Flag (Classes H) ≃ ℂ) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (card_flags finite (P := Classes H))
  obtain ⟨g⟩ := infinite_classes_continuum hi
  exact ⟨e.trans g⟩


theorem cardinalities_finite (H : HF) :
    (Set.range fun s : Flag (Classes H) ↦ (s : Set (Classes H)).ncard).Finite :=
  (Set.finite_Iic _).subset (by rintro _ ⟨s,rfl⟩; exact size_bound s)

theorem infinite_length (hi : Infinite (Classes H)) :
    ∃ d, Infinite (Sized (Classes H) (d+1)) := by
  let ν : Flag (Classes H) → ℕ := fun s ↦ (s : Set (Classes H)).ncard
  by_contra he
  have hf (m : ℕ) : (ν ⁻¹' {m}).Finite := by
    cases m with
    | zero =>
      have hz : ν ⁻¹' {0} = ∅ := Set.eq_empty_of_forall_notMem fun s h ↦
        (flag_nonempty s).ne_empty ((Set.ncard_eq_zero (finite s)).mp h)
      rw [hz]
      exact Set.finite_empty
    | succ d =>
      exact Set.finite_coe_iff.mp (not_infinite_iff_finite.mp (fun h ↦ he ⟨d,h⟩))
  obtain ⟨e⟩ := flags_continuum hi
  letI := Infinite.of_injective _ e.symm.injective
  apply Set.infinite_univ (α := Flag (Classes H))
  exact Set.Finite.of_finite_fibers ν ((cardinalities_finite H).subset
    (Set.image_subset_range _ _)) (fun m _ ↦ (hf m).inter_of_right _)

end FiniteHilbert.Flags
