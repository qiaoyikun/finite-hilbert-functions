import FiniteHilbert.OrbitClosureGraph
import FiniteHilbert.RelationCalculus
import FiniteHilbert.Immediate

/-!
# Constructibility of the specialization and cover relations

For every Hilbert function, the graph of each of the three relations
is constructible on pairs of radical tables. The direction in each
case is source to specialization.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H K : HF}

theorem ConstructibleRel.congr {R S : Classes H → Classes K → Prop} (h : ConstructibleRel R)
    (he : ∀ a b, R a b ↔ S a b) : ConstructibleRel S :=
  (show R = S from funext fun a ↦ funext fun b ↦ propext (he a b)) ▸ h

theorem specialization_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ b ≤ a) := by
  refine of_affine (P := fun x y ↦ y ∈ Uniform.degenerations _ x)
    (Uniform.degeneration_graph _) ?_
  intro u v
  simp only [Uniform.degenerations,Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates,
    ofLaw_le_iff]

theorem isomorphism_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ a = b) :=
  ((specialization_graph H).flip.inter (specialization_graph H)).congr
    fun _ _ ↦ le_antisymm_iff.symm

theorem strict_specialization_graph (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ b < a) :=
  ((specialization_graph H).diff (specialization_graph H).flip).congr
    fun _ _ ↦ lt_iff_le_not_ge.symm

/-- The full graph is constructible even when both projections have
positive-dimensional families of classes as fibers. -/
theorem hasse_graph (H : HF) : ConstructibleRel (Arrow (P := Classes H)) := by
  have h := strict_specialization_graph H
  apply (h.diff (h.comp h)).congr
  intro a b
  exact ⟨fun ⟨hlt,hn⟩ ↦ ⟨hlt,fun c hbc hca ↦ hn ⟨c,hca,hbc⟩⟩,
    fun ha ↦ ⟨ha.1,fun ⟨_,hca,hbc⟩ ↦ ha.2 hbc hca⟩⟩

theorem constructible_targets (a : Classes H) : Constructible {b | Arrow a b} :=
  (hasse_graph H).section_right a

theorem constructible_sources (b : Classes H) : Constructible {a | Arrow a b} :=
  (hasse_graph H).flip.section_right b

theorem constructible_generizations (b : Classes H) : Constructible (Set.Ici b) :=
  (specialization_graph H).flip.section_right b

theorem constructible_above (b : Classes H) : Constructible (Set.Ioi b) :=
  (strict_specialization_graph H).flip.section_right b

end FiniteHilbert.Moduli
