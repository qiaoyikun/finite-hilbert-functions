import FiniteHilbert.ClassTopology
import FiniteHilbert.BoundaryDimension

/-! Relative boundaries and locally closed orbits in all three spaces. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H : HF}

theorem closure_singleton (a : Classes H) : closure {a} = Set.Iic a := by
  ext b
  exact specializes_iff_mem_closure.symm.trans (specializes_iff a b)

theorem boundary_laws (a : Classes H) :
    Presentation.laws (Set.Iio a) = X H ∩ orbitBoundary (rep a).val := by
  ext z
  by_cases hz : z ∈ X H
  · let b : Locus H := ⟨z,hz⟩
    rw [show z ∈ Presentation.laws (Set.Iio a) ↔ ofLaw b < a from Presentation.mem_laws _ b,
      lt_iff_le_and_ne,ne_eq,eq_comm (a := ofLaw b) (b := a)]
    exact and_congr (relative_closure_iff b a).symm
      (not_congr (eq_ofLaw_iff a b)) |>.trans and_assoc
  exact iff_of_false (fun h ↦ hz (Presentation.laws_subset _ h)) (fun h ↦ hz h.1)

theorem boundary_closed (a : Classes H) : IsClosed (Set.Iio a) := by
  apply isClosed_of_closure_subset
  intro b hb
  obtain ⟨z,rfl⟩ := LawSpace.surjective H b
  rw [mem_closure,boundary_laws] at hb
  have he := lawClosure_mono Set.inter_subset_right hb
  rw [FiniteHilbert.boundary_closed] at he
  exact (Presentation.mem_laws _ z.locus).mp (by rw [boundary_laws]; exact ⟨z.mem,he⟩)

/-- The point of the class space is locally closed even at positive modality. -/
theorem locallyClosed (a : Classes H) : IsLocallyClosed ({a} : Set (Classes H)) := by
  refine ⟨(Set.Iio a)ᶜ,closure {a},(boundary_closed a).isOpen_compl,isClosed_closure,?_⟩
  rw [closure_singleton]
  ext b
  change b = a ↔ ¬ b < a ∧ b ≤ a
  exact ⟨by rintro rfl; exact ⟨lt_irrefl _,le_rfl⟩,fun h ↦ h.2.eq_or_lt.resolve_right h.1⟩

theorem law_locallyClosed (a : Classes H) :
    IsLocallyClosed (LawSpace.classOf ⁻¹' {a}) :=
  (locallyClosed a).preimage (quotient_laws H).continuous

theorem ideal_locallyClosed (a : Classes H) :
    IsLocallyClosed (Presentation.fiber a) :=
  (locallyClosed a).preimage (quotient_ideals H).continuous

theorem law_boundary_dim (a : Classes H) :
    lawDim (Presentation.laws (Set.Iio a)) < lawDim (orbit a) := by
  rw [boundary_laws]
  exact lt_of_le_of_lt (lawDim_mono Set.inter_subset_right) (boundary_dim_lt _)

private theorem add_natDim_lt (a b : Dim) (n : ℕ) :
    a + natDim n < b + natDim n ↔ a < b := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp only [natDim,WithBot.bot_add,← WithBot.coe_add,WithBot.coe_lt_coe,
      ENat.add_lt_add_iff_right (ENat.coe_ne_top n),WithBot.bot_lt_coe,not_lt_bot]

/-- Dimension comparisons transport even when the unions are empty or infinite. -/
theorem dim_lt_iff (S T : Set (Classes H)) :
    lawDim (Presentation.laws S) < lawDim (Presentation.laws T) ↔
      idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' S)) <
        idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' T)) := by
  rw [← add_natDim_lt _ _ (embDim H * radicalDim H),Presentation.dimension,
    Presentation.dimension,add_natDim_lt]

theorem ideal_boundary_dim (a : Classes H) :
    idealDim H (Presentation.Space.J '' (Presentation.classOf ⁻¹' Set.Iio a)) <
      idealDim H (Presentation.Space.J '' Presentation.fiber a) := by
  apply (dim_lt_iff (Set.Iio a) {a}).mp
  rw [Presentation.laws_singleton]
  exact law_boundary_dim a

/-- This applies to any finite collection of distinct classes of the
same orbit dimension, also when there are infinitely many other orbits. -/
theorem antichain_locallyClosed {S : Set (Classes H)} (hs : S.Finite)
    (ha : IsAntichain (· ≤ ·) S) : IsLocallyClosed S := by
  refine ⟨(⋃ x ∈ S, Set.Iio x)ᶜ, closure S,
    (hs.isClosed_biUnion (f := Set.Iio) fun x _ ↦ boundary_closed x).isOpen_compl,
    isClosed_closure,?_⟩
  ext b
  constructor
  · intro hb
    refine ⟨fun h ↦ ?_,subset_closure hb⟩
    obtain ⟨x,hx,hlt⟩ := Set.mem_iUnion₂.mp h
    exact hlt.ne (ha.eq hb hx hlt.le)
  rintro ⟨hb,h⟩
  rw [closure_eq hs] at h
  obtain ⟨a,ha,hba⟩ := mem_lowerClosure.mp h
  rcases hba.eq_or_lt with rfl|hl
  · exact ha
  exact (hb (Set.mem_iUnion₂.mpr ⟨a,ha,hl⟩)).elim

end FiniteHilbert.Moduli
