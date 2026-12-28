import FiniteHilbert.AlgebraicPoints
import FiniteHilbert.InfiniteRows
import FiniteHilbert.InfiniteDiagrams

/-!
# The dimension of the Hasse diagram in class coordinates

Any infinite Hilbert locus has a positive-dimensional arrow
relation. In modality one only dimensions one and two occur.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H K : HF} {R : Classes H → Classes K → Prop}

theorem pairDimension_positive (hr : ConstructibleRel R) :
    natDim 1 ≤ pairDimension R ↔ Infinite {p : Classes H × Classes K // R p.1 p.2} := by
  let f := fun p : {p : Classes H × Classes K // R p.1 p.2} ↦
    Sum.elim (code p.val.1) (code p.val.2)
  have hi : Function.Injective f := by
    intro p q he
    exact Subtype.ext (Prod.ext
      (code_injective (funext fun i ↦ congrFun he (.inl i)))
      (code_injective (funext fun i ↦ congrFun he (.inr i))))
  have he : Fibers.graph (pairCodes R) = Set.range f := by
    ext z
    constructor
    · rintro ⟨a,b,ha,hb,hab⟩
      refine ⟨⟨(a,b),hab⟩,funext fun i ↦ ?_⟩
      cases i with
      | inl i => exact (congrFun ha i).symm
      | inr i => exact (congrFun hb i).symm
    rintro ⟨p,rfl⟩
    exact ⟨_,_,rfl,rfl,p.property⟩
  rw [pairDimension,positive_dimension_iff (code_relation_iff.mpr hr),he,Set.infinite_range_iff hi]

def arrowDimension (H : HF) := pairDimension (Arrow (P := Classes H))

theorem positive_arrow_iff (H : HF) :
    natDim 1 ≤ arrowDimension H ↔ ModalityAtLeast H 1 := by
  rw [arrowDimension,pairDimension_positive (hasse_graph H),← code_modality,
    positive_dimension_iff (code_range H),Set.infinite_range_iff code_injective]
  change Infinite (Edges (Classes H)) ↔ Infinite (Classes H)
  constructor
  · intro h
    rw [← not_finite_iff_infinite]
    intro hf
    exact (not_finite_iff_infinite.mpr h) inferInstance
  intro h
  obtain ⟨e⟩ := edge_continuum H
  exact Infinite.of_injective e.symm e.symm.injective

theorem arrow_two_targets (h : ModalityAtMost H 1) :
    arrowDimension H = natDim 2 ↔ {a : Classes H | Infinite (Targets a)}.Infinite := by
  rw [arrowDimension,pairDimension_two_iff (hasse_graph H) h h]
  exact Iff.of_eq (congrArg Set.Infinite (Set.ext fun _ ↦ Set.infinite_coe_iff.symm))

theorem arrow_two_sources (h : ModalityAtMost H 1) :
    arrowDimension H = natDim 2 ↔ {a : Classes H | Infinite (Sources a)}.Infinite := by
  rw [arrowDimension,pairDimension_two_iff (hasse_graph H) h h,
    infiniteRows_flip (hasse_graph H) h h]
  exact Iff.of_eq (congrArg Set.Infinite (Set.ext fun _ ↦ Set.infinite_coe_iff.symm))

theorem arrow_dichotomy (h : ModalityExactly H 1) :
    arrowDimension H = natDim 1 ∨ arrowDimension H = natDim 2 := by
  have hl := (positive_arrow_iff H).mpr h.1
  have hu : arrowDimension H ≤ natDim 2 := pairDimension_le (hasse_graph H) h.2 h.2
  obtain ⟨r,he⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim hl)
  change arrowDimension H = natDim r at he
  rw [he,natDim_le_natDim] at hl hu
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
  · exact Or.inl he
  exact Or.inr he

end FiniteHilbert.Parameters
