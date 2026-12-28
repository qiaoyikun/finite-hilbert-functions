import FiniteHilbert.MaximalComponents
import FiniteHilbert.LocallyClosed
import FiniteHilbert.Classification

/-!
# Each outgoing Hasse arrow labels a component of the orbit boundary

It suffices to assume that the given vertex has finitely many outgoing
arrows. We count the components with their source orbit remembered.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H : HF}

abbrev Targets (a : Classes H) := {b : Classes H // Arrow a b}

theorem max_target {a : Classes H} (b : Set.Iio a) :
    IsMax b ↔ Arrow a b.val := by
  rw [isMax_iff_forall_not_lt]
  exact ⟨fun h ↦ ⟨b.property,fun z hb hz ↦ h ⟨z,hz⟩ hb⟩,
    fun h z hz ↦ h.2 hz z.property⟩

def targetMaxima (a : Classes H) : Targets a ≃ {b : Set.Iio a // IsMax b} where
  toFun b := ⟨⟨b.val,b.property.1⟩,(max_target _).mpr b.property⟩
  invFun b := ⟨b.val.val,(max_target _).mp b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_targets_iff (a : Classes H) :
    Finite (Targets a) ↔
      ∀ U ∈ irreducibleComponents (Set.Iio a), ∃ b : Set.Iio a, closure {b} = U := by
  rw [← finite_maxima_iff]
  exact (targetMaxima a).finite_iff

def targetComponents (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (Set.Iio a)) := by
  haveI := Finite.of_equiv _ (targetMaxima a)
  exact (targetMaxima a).trans (maximalComponents _)

theorem targetComponents_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetComponents a b).val = {z : Set.Iio a | z.val ≤ b.val} := rfl

def lawBoundary (a : Classes H) := LawSpace.classOf ⁻¹' Set.Iio a

def idealBoundary (a : Classes H) := Presentation.classOf ⁻¹' Set.Iio a

theorem lawBoundary_eq (a : Classes H) :
    lawBoundary a = closure (LawSpace.classOf ⁻¹' {a}) \ (LawSpace.classOf ⁻¹' {a}) := by
  rw [← closure_laws,closure_singleton]
  ext b
  change b.classOf < a ↔ b.classOf ≤ a ∧ b.classOf ≠ a
  exact lt_iff_le_and_ne

theorem idealBoundary_eq (a : Classes H) :
    idealBoundary a = closure (Presentation.fiber a) \ Presentation.fiber a := by
  ext K
  rw [Set.mem_diff,Presentation.mem_orbit_closure]
  change Presentation.classOf K < a ↔ Presentation.classOf K ≤ a ∧ Presentation.classOf K ≠ a
  exact lt_iff_le_and_ne

def targetLaws (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (lawBoundary a)) :=
  (targetComponents a).trans (lawSubsetComponents _).symm

def targetIdeals (a : Classes H) [Finite (Targets a)] :
    Targets a ≃ ↥(irreducibleComponents (idealBoundary a)) :=
  (targetComponents a).trans (idealSubsetComponents _).symm

theorem targetLaws_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetLaws a b).val = {z : lawBoundary a | z.val.classOf ≤ b.val} := rfl

theorem targetIdeals_apply (a : Classes H) [Finite (Targets a)] (b : Targets a) :
    (targetIdeals a b).val = {z : idealBoundary a | Presentation.classOf z.val ≤ b.val} := rfl

def edgeTargets (H : HF) : Edges (Classes H) ≃ (Σ a : Classes H, Targets a) where
  toFun e := ⟨e.val.1,e.val.2,e.property⟩
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem edge_count (r : Row H) :
    Nat.card (Σ a : Classes H, ↥(irreducibleComponents (lawBoundary a))) = r.numbers.2 ∧
    Nat.card (Σ a : Classes H, ↥(irreducibleComponents (idealBoundary a))) = r.numbers.2 := by
  letI := r.finite
  exact ⟨(Nat.card_congr ((edgeTargets H).trans
      (Equiv.sigmaCongrRight (fun a ↦ targetLaws a)))).symm.trans r.counts.covers,
    (Nat.card_congr ((edgeTargets H).trans
      (Equiv.sigmaCongrRight (fun a ↦ targetIdeals a)))).symm.trans r.counts.covers⟩

end FiniteHilbert.Moduli
