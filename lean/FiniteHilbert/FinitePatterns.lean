import FiniteHilbert.DiagramTuples
import FiniteHilbert.UniformValency

/-!
# Finite labelled configurations over a common finite extension

Orders, covers, dimensions and both valencies in the *ambient*
diagram can be kept simultaneously. Every original vertex with
an algebraic form is kept fixed.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ}

theorem twist_valencies (σ : ℂ ≃+* ℂ) (a : Classes H) :
    valencies (twistOrder σ H a) = valencies a :=
  valencies_congr (twistOrder σ H) a

variable {ι : Type*} (k : Subfield ℂ)

/-- Coordinates in a tuple may repeat. The order conditions also
preserve and reflect equality. -/
def SameData (x y : ι → Classes H) : Prop :=
  ∀ i, (count k (x i) = 0 → y i = x i) ∧
    orbitDimension (y i) = orbitDimension (x i) ∧
    valencies (y i) = valencies (x i) ∧
    ∀ j, (y i ≤ y j ↔ x i ≤ x j) ∧ (Arrow (y i) (y j) ↔ Arrow (x i) (x j))

theorem same_refl (x : ι → Classes H) : SameData k x x :=
  fun _ ↦ ⟨fun _ ↦ rfl,rfl,rfl,fun _ ↦ ⟨Iff.rfl,Iff.rfl⟩⟩

theorem same_test (x : Fin n → Classes H) : Testable (SameData k x) := by
  unfold SameData
  apply Testable.every
  intro i
  apply Testable.and
  · by_cases hi : count k (x i) = 0
    · simp only [hi,true_implies]
      exact Testable.unary ((isomorphism_graph H).flip.section_right (x i)) i
    intro _ _
    exact ⟨Set.univ,constructible_univ,fun _ _ _ ↦
      ⟨fun _ h ↦ False.elim (hi h),fun _ ↦ Set.mem_univ _⟩⟩
  apply Testable.and (Testable.unary (constructible_stratum H (orbitDimension (x i))) i)
  apply Testable.and (Testable.unary (valency_locus H (valencies (x i))) i)
  apply Testable.every
  intro j
  exact Testable.and
    (Testable.iff_const (Testable.binary (specialization_graph H).flip i j) _)
    (Testable.iff_const (Testable.binary (hasse_graph H) i j) _)

theorem simultaneous (x : Fin n → Classes H) :
    ∃ y, SameData k x y ∧ ∀ i, count k (y i) = 0 := by
  let A := {i | count k (x i) = 0}
  obtain ⟨B,hb,ha,he⟩ := parameters_for_tuple (k := k)
    (fun i : A ↦ x i.val) (fun i ↦ i.property)
  refine Testable.witness (same_test k x) hb ha ?_ ⟨x,same_refl k x⟩
  intro σ hσ y hy i
  obtain ⟨h0,h1,h2,h3⟩ := hy i
  refine ⟨?_,(hσ.dimension _).trans h1,(twist_valencies _ _).trans h2,fun j ↦ ?_⟩
  · intro hi
    exact (congrArg (twistOrder σ H) (h0 hi)).trans (he σ hσ ⟨i,hi⟩)
  exact ⟨(twistOrder σ H).le_iff_le.trans (h3 j).1,(twist_arrow σ _ _).trans (h3 j).2⟩

theorem finite_pattern [Finite ι] (x : ι → Classes H) :
    ∃ (y : ι → Classes H) (L : IntermediateField k ℂ), SameData k x y ∧
      FiniteDimensional k L ∧ (∀ i, count k (y i) = 0) ∧ ∀ i, Descent.HasForm L (y i) := by
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨v,hv,ha⟩ := simultaneous k (x ∘ e.symm)
  obtain ⟨L,hL,he⟩ := common_extension k (Set.finite_range v)
    (by rintro _ ⟨i,rfl⟩; exact ha i)
  refine ⟨v ∘ e,L,?_,hL,fun i ↦ ha (e i),fun i ↦ he _ (Set.mem_range_self (e i))⟩
  intro i
  have hi := hv (e i)
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hi ⊢
  refine ⟨hi.1,hi.2.1,hi.2.2.1,fun j ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using hi.2.2.2 (e j)

theorem SameData.eq_iff {x y : ι → Classes H} (h : SameData k x y) (i j : ι) :
    y i = y j ↔ x i = x j := by
  rw [le_antisymm_iff,le_antisymm_iff (a := x i),((h i).2.2.2 j).1,((h j).2.2.2 i).1]

theorem same_valencies (H : HF) :
    Set.range (fun a : {a : Classes H // count k a = 0} ↦ valencies a.val) =
      Set.range (valencies (H := H)) := by
  refine Set.Subset.antisymm (by rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩) ?_
  rintro _ ⟨a,rfl⟩
  obtain ⟨v,hs,hv⟩ := simultaneous k (fun _ : Fin 1 ↦ a)
  exact ⟨⟨v 0,hv 0⟩,(hs 0).2.2.1⟩

end FiniteHilbert.Diagrams
