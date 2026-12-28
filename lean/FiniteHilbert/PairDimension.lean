import FiniteHilbert.CorrespondenceDimension
import FiniteHilbert.JointParameters

/-!
# Dimension of a constructible relation on unmarked classes

Measure dimension on the graph in pairs of coefficient invariants.
A pair of minimum tables realizes the corresponding joint rank.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {H K : HF} {R : Classes H → Classes K → Prop}

def pairDimension (R : Classes H → Classes K → Prop) :=
  affineDim (Fibers.graph (pairCodes R))

theorem pair_rank (k : Subfield ℂ) (a : Classes H) (b : Classes K) :
    trSize k (Set.range (Sum.elim (code a) (code b))) =
      count k a + count (classField k a) b := by
  rw [Set.Sum.elim_range,← trSize_tower k (Set.finite_range _) (Set.finite_range _),
    ← classField_code,code_rank,code_rank]

private theorem pair_mem {ι κ : Type} {z : ι ⊕ κ → ℂ} {x : ι → ℂ} {y : κ → ℂ}
    (hx : z ∘ Sum.inl = x) (hy : z ∘ Sum.inr = y) : z = Sum.elim x y := by
  funext i
  cases i with
  | inl i => exact congrFun hx i
  | inr i => exact congrFun hy i

theorem InvariantRelation.flip (h : InvariantRelation k R) :
    InvariantRelation k (fun b a ↦ R a b) := fun σ hσ _ _ ↦ h σ hσ _ _

theorem InvariantRelation.stable (h : InvariantRelation k R) :
    Stable k ∅ (Fibers.graph (pairCodes R)) := by
  rintro σ hσ z ⟨a,b,ha,hb,hab⟩
  rw [pair_mem ha hb]
  exact ⟨_,_,(code_twist σ a).symm,(code_twist σ b).symm,h σ hσ a b hab⟩

theorem InvariantRelation.dimension_over (h : InvariantRelation k R)
    (hr : ConstructibleRel R) (r : ℕ) :
    natDim r ≤ pairDimension R ∧ Available k r ↔
      ∃ a b, R a b ∧ count k a + count (classField k a) b = r := by
  rw [pairDimension,h.stable.dimension_iff (code_relation_iff.mpr hr)]
  constructor
  · rintro ⟨z,⟨a,b,ha,hb,hab⟩,hz⟩
    rw [pair_mem ha hb,pair_rank] at hz
    exact ⟨a,b,hab,hz⟩
  rintro ⟨a,b,hab,he⟩
  exact ⟨Sum.elim (code a) (code b),⟨a,b,rfl,rfl,hab⟩,(pair_rank _ _ _).trans he⟩

theorem InvariantRelation.dimension [Countable k] (h : InvariantRelation k R)
    (hr : ConstructibleRel R) (r : ℕ) :
    natDim r ≤ pairDimension R ↔
      ∃ a b, R a b ∧ count k a + count (classField k a) b = r := by
  rw [← h.dimension_over hr, and_iff_left (available_countable _ _)]

theorem count_upper {m : ℕ} (h : ModalityAtMost H m) (k : Subfield ℂ) (a : Classes H) :
    count k a ≤ m := by
  by_contra! hn
  exact h (modalityAtLeast_mono hn (modality_count k a))


theorem pairDimension_le {m n : ℕ} (hr : ConstructibleRel R)
    (ha : ModalityAtMost H m) (hb : ModalityAtMost K n) :
    pairDimension R ≤ natDim (m+n) := by
  obtain ⟨k,hk,h⟩ := hr.countable_base
  rcases Set.eq_empty_or_nonempty (Fibers.graph (pairCodes R)) with he|he
  · rw [pairDimension,he,affineDim_empty]
    exact bot_le
  obtain ⟨r,hd⟩ := Fibers.affine_nat he
  change pairDimension R = natDim r at hd
  obtain ⟨a,b,_,rfl⟩ := (h.dimension hr r).mp hd.ge
  exact hd.le.trans (natDim_le_natDim.mpr (Nat.add_le_add
    (count_upper ha _ _) (count_upper hb _ _)))

theorem pairDimension_flip_iff (hr : ConstructibleRel R) (r : ℕ) :
    natDim r ≤ pairDimension (fun b a ↦ R a b) ↔ natDim r ≤ pairDimension R := by
  obtain ⟨k,hk,h⟩ := hr.countable_base
  rw [h.flip.dimension hr.flip,h.dimension hr]
  exact ⟨fun ⟨b,a,hab,he⟩ ↦ ⟨a,b,hab,(joint_comm k a b).trans he⟩,
    fun ⟨a,b,hab,he⟩ ↦ ⟨b,a,hab,(joint_comm k b a).trans he⟩⟩

end FiniteHilbert.Parameters
