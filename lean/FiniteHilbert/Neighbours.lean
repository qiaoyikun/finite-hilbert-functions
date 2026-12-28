import FiniteHilbert.HasseRelation
import FiniteHilbert.MaximalStrata

/-!
# Neighbours and extrema in arbitrary constructible families of classes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H : HF} {S : Set (Classes H)}

abbrev Sources (b : Classes H) := {a // Arrow a b}

theorem Constructible.dichotomy (hs : Constructible S) : S.Finite ∨ Nonempty (S ≃ ℂ) :=
  or_iff_not_imp_left.mpr hs.continuum

theorem Constructible.finite_iff_countable (hs : Constructible S) :
    S.Finite ↔ S.Countable := by
  refine ⟨Set.Finite.countable,fun hc ↦ ?_⟩
  by_contra hi
  obtain ⟨e⟩ := hs.continuum hi
  letI := Set.countable_coe_iff.mpr hc
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable (Countable.of_equiv _ e)

theorem sources_continuum (b : Classes H) [Infinite (Sources b)] :
    Nonempty (Sources b ≃ ℂ) :=
  (constructible_sources b).continuum (Set.infinite_coe_iff.mp (inferInstanceAs (Infinite (Sources b))))

theorem neighbours (a : Classes H) :
    (Finite (Sources a) ∨ Nonempty (Sources a ≃ ℂ)) ∧
    (Finite (Targets a) ∨ Nonempty (Targets a ≃ ℂ)) :=
  ⟨(constructible_sources a).dichotomy.imp_left Set.Finite.to_subtype,
   (constructible_targets a).dichotomy.imp_left Set.Finite.to_subtype⟩

def minima (S : Set (Classes H)) := {a | Minimal (· ∈ S) a}

theorem Constructible.minima (hs : Constructible S) : Constructible (Moduli.minima S) := by
  convert hs.diff ((strict_specialization_graph H).preimage hs) using 1
  ext x
  simp only [Moduli.minima,Set.mem_setOf_eq,Set.mem_diff,minimal_iff_forall_lt,
    not_exists,not_and]
  exact and_congr_right fun _ ↦ ⟨fun h y hy hl ↦ h hl hy,fun h y hl hy ↦ h y hy hl⟩

theorem Constructible.maxima (hs : Constructible S) : Constructible (Moduli.maxima S) := by
  convert hs.diff ((strict_specialization_graph H).flip.preimage hs) using 1
  ext x
  simp only [Moduli.maxima,Set.mem_setOf_eq,Set.mem_diff,maximal_iff_forall_gt,
    not_exists,not_and]
  exact and_congr_right fun _ ↦ ⟨fun h y hy hl ↦ h hl hy,fun h y hl hy ↦ h y hy hl⟩

/-- The two directions of the order and of the Hasse diagram, after
restriction to any constructible vertex set. -/
theorem Constructible.neighbours (hs : Constructible S) (a : Classes H) :
    Constructible (S ∩ Set.Iic a) ∧ Constructible (S ∩ Set.Ici a) ∧
    Constructible {x ∈ S | Arrow a x} ∧ Constructible {x ∈ S | Arrow x a} :=
  ⟨hs.inter ((specialization_graph H).section_right a),
    hs.inter (constructible_generizations a),
    hs.inter (constructible_targets a), hs.inter (constructible_sources a)⟩

end FiniteHilbert.Moduli
