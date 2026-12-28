import FiniteHilbert.BoundaryRanks
import FiniteHilbert.DropCounts
import FiniteHilbert.Heights

/-! Equidimensional boundaries characterize gradability in the finite list. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert
open Fixed Moduli

variable {H : HF}

theorem Moduli.EqualTargets.chain {n : ℕ} (e : Fin n ≃o Classes H) :
    ∀ a : Classes H, EqualTargets a := by
  intro a b c hb hc
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  obtain ⟨k,rfl⟩ := e.surjective c
  have hj := (chain_cov _ _).mp ((apply_covBy_apply_iff e).mp hb)
  have hk := (chain_cov _ _).mp ((apply_covBy_apply_iff e).mp hc)
  rw [show j = k from Fin.ext (by omega)]

theorem Twelve.equal_targets (s : ℕ) :
    ∀ a : Classes (HilbertModality.Ternary.F s), EqualTargets a := by
  have he : ∀ i j k, j ∈ f12.children i → k ∈ f12.children i →
      Twelve.pairDimension j = Twelve.pairDimension k := by decide
  intro a b c hb hc
  obtain ⟨i,rfl⟩ := (Twelve.diagram s).surjective a
  obtain ⟨j,rfl⟩ := (Twelve.diagram s).surjective b
  obtain ⟨k,rfl⟩ := (Twelve.diagram s).surjective c
  obtain ⟨u,rfl⟩ := f12.enum.surjective j
  obtain ⟨v,rfl⟩ := f12.enum.surjective k
  have hu := (f12.edge_iff _ _).mp ((apply_covBy_apply_iff _).mp hb)
  have hv := (f12.edge_iff _ _).mp ((apply_covBy_apply_iff _).mp hc)
  rw [Presentation.orbit_shift,Presentation.orbit_shift,Twelve.dimension_list,
    Twelve.dimension_list,he i.idx u v hu hv]

namespace Pencils

variable (e : pencils.Vertex ≃o Classes H)
  (he : ∀ i, Presentation.fiberDimension (e (pencils.enum i)) = dimensions i)

theorem fourth_targets (x : Classes H) :
    Arrow (e (pencils.enum 3)) x ↔ x = e (pencils.enum 4) ∨ x = e (pencils.enum 5) := by
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := pencils.enum.surjective i
  rw [Arrow,apply_covBy_apply_iff,pencils.edge_iff,e.injective.eq_iff,e.injective.eq_iff,
    pencils.enum.injective.eq_iff,pencils.enum.injective.eq_iff]
  change j ∈ ([4,5] : List (Fin 8)) ↔ _
  simp

theorem fourth_count : Nat.card (Targets (e (pencils.enum 3))) = 2 := by
  have hx := (fourth_targets e _).mpr (.inl rfl)
  have hy := (fourth_targets e _).mpr (.inr rfl)
  refine Nat.card_eq_two_iff.mpr ⟨⟨_,hx⟩,⟨_,hy⟩,?_,?_⟩
  · intro h
    exact (by decide : (4 : Fin 8) ≠ 5)
      (pencils.enum.injective (e.injective (congrArg Subtype.val h)))
  apply Set.eq_univ_of_forall
  intro z
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ((fourth_targets e z.val).mp z.property).imp Subtype.ext Subtype.ext

include he in
theorem equal_targets_iff (a : Classes H) :
    EqualTargets a ↔ a ≠ e (pencils.enum 3) := by
  classical
  constructor
  · rintro h rfl
    have h' := h _ _ ((fourth_targets e _).mpr (.inl rfl)) ((fourth_targets e _).mpr (.inr rfl))
    rw [Presentation.orbit_shift,Presentation.orbit_shift,he,he] at h'
    exact (by decide : dimensions 4 ≠ dimensions 5) (Nat.add_right_cancel h')
  intro ha b c hb hc
  have hb' := ((arrow_drops e he).2 a b hb).1
  have hc' := ((arrow_drops e he).2 a c hc).1
  simp only [ha,false_and,↓reduceIte] at hb' hc'
  omega

include he in
theorem fourth_boundary (a : Classes H) :
    (PureIdealBoundary a ↔ a ≠ e (pencils.enum 3)) ∧
    (PureLawBoundary a ↔ a ≠ e (pencils.enum 3)) := by
  letI := Finite.of_equiv _ e.toEquiv
  exact ⟨(ideal_pure_iff a).trans (equal_targets_iff e he a),
    (law_pure_iff a).trans (equal_targets_iff e he a)⟩

include he in
theorem fourth_components :
    let a := e (pencils.enum 3)
    Nat.card (↥(irreducibleComponents (idealBoundary a))) = 2 ∧
    Nat.card (↥(irreducibleComponents (lawBoundary a))) = 2 ∧
    Set.range (idealComponentDim a) = {natDim 5,natDim 4} ∧
    Set.range (lawComponentDim a) =
      {natDim (5 + Presentation.offset H),natDim (4 + Presentation.offset H)} := by
  letI := Finite.of_equiv _ e.toEquiv
  let a := e (pencils.enum 3)
  refine ⟨(Nat.card_congr (targetIdeals a)).symm.trans (fourth_count e),
    (Nat.card_congr (targetLaws a)).symm.trans (fourth_count e),?_⟩
  have h {α : Type} (f : Classes H → α) :
      Set.range (fun b : Targets a ↦ f b.val) =
        {f (e (pencils.enum 4)),f (e (pencils.enum 5))} := by
    ext z
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨b,rfl⟩
      exact ((fourth_targets e _).mp b.property).imp (congrArg f) (congrArg f)
    rintro (rfl | rfl)
    · exact ⟨⟨_,(fourth_targets e _).mpr (.inl rfl)⟩,rfl⟩
    exact ⟨⟨_,(fourth_targets e _).mpr (.inr rfl)⟩,rfl⟩
  change Set.range (idealComponentDim a) = _ ∧ Set.range (lawComponentDim a) = _
  rw [← (targetIdeals a).surjective.range_comp (idealComponentDim a),
    ← (targetLaws a).surjective.range_comp (lawComponentDim a)]
  simp only [Function.comp_def,ideal_target_dim,law_target_dim]
  rw [h (fun b ↦ natDim (Presentation.fiberDimension b)),h (fun b ↦ natDim (orbitDimension b)),
    Presentation.orbit_shift,Presentation.orbit_shift,he,he]
  exact ⟨rfl,rfl⟩

end Pencils

theorem Row.equalTargets_iff (r : Row H) :
    (∀ a : Classes H, EqualTargets a) ↔ ¬PencilFunction H := by
  constructor
  · intro ht h
    obtain ⟨e,he⟩ := Pencils.pencil_profile h
    exact (Pencils.equal_targets_iff e he _).mp (ht _) rfl
  intro h
  by_cases hu : r.largeCount = 0
  · intro a b c hb hc
    have h' := r.unit_iff.mpr hu
    exact Nat.add_right_cancel ((h' hb).trans (h' hc).symm)
  cases r <;> try exact (hu rfl).elim
  · rename_i n s hn hs
    exact EqualTargets.chain (Stretch.diagram (by omega : 1 ≤ n) hs)
  · rename_i n hn
    exact EqualTargets.chain (OneQuadric.diagram (by omega : 2 ≤ n))
  · exact (h (.inl rfl)).elim
  · exact (h (.inr rfl)).elim
  · exact EqualTargets.chain (Eleven.diagram Eleven.basis.some)
  · rename_i s hs
    match s with
    | 0 | 1 => omega
    | t+2 => exact Twelve.equal_targets t

theorem Row.pure_boundaries (r : Row H) :
    ((∀ a : Classes H, PureLawBoundary a) ↔ Nonempty (GradeOrder ℕ (Classes H))) ∧
    ((∀ a : Classes H, PureIdealBoundary a) ↔ Nonempty (GradeOrder ℕ (Classes H))) := by
  letI := r.finite
  simp only [law_pure_iff,ideal_pure_iff,r.grade_iff,r.equalTargets_iff,and_self]

end FiniteHilbert
