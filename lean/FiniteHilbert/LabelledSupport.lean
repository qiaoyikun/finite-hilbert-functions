import FiniteHilbert.WeightLabels
import FiniteHilbert.TransitiveWeights
import FiniteHilbert.WeightRigidity

/-! Apply the labelled construction to an arbitrary weighted support. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters

variable {y : Set.range u → ℂ}

theorem transitive_of_labels (hy : Function.Injective y) (h : LabelledNodes k (weightLabel u) y) :
    TransitiveWeights k (y ∘ slot u) := by
  constructor
  · apply coefficients_of_stable
    intro σ hσ i
    obtain ⟨z,hz,he⟩ := h.stable σ hσ (slot u i)
    obtain ⟨j,rfl⟩ := slot_surjective u z
    refine ⟨j,he,?_⟩
    rw [slot_mult hy,slot_mult hy,← label_slot,← label_slot u j,hz]
  intro i j hm
  rw [slot_mult hy,slot_mult hy] at hm
  apply h.transitive
  exact Fin.ext (by simp only [label_slot,hm])

theorem reflects_marks (hy : Function.Injective y) (h : ReflectsCross (fun z : Set.range u ↦ z.val) y)
    (he : Marked.vector (y ∘ slot u) i = Marked.vector (y ∘ slot u) j) :
    Marked.vector u i = Marked.vector u j := by
  obtain ⟨π,hπ,hij⟩ := Marked.same_vector.mp he
  exact Marked.same_vector.mpr ⟨π,h.images Subtype.val_injective hy
    (a := slot u) (b := slot u ∘ π) hπ,hij⟩

theorem count_of_labels {F : Subfield ℂ} (hu : IndependentSupport F u)
    (hy : Function.Injective y) (h : ReflectsCross (fun z : Set.range u ↦ z.val) y) (m : ℕ) :
    (Marked.vectors (y ∘ slot u) (· = m)).card = weightBound (y ∘ slot u) m := by
  apply count_of_rigid
  intro hp i j
  have hp' : ¬ PairedOrSmall u := mt (slot_blocks hy).profile.paired.mp hp
  exact ⟨fun he ↦ (slot_blocks hy i j).mp ((hu.marks_iff hp').mp (reflects_marks hy h he)),
    Marked.same_point⟩

theorem shaped_nodes {F : Subfield ℂ} (hu : IndependentSupport F u)
    (hk : ∀ m, 0 < weightCount u m → HasDegree k (weightCount u m))
    {p : MvPolynomial (Set.range u) ℂ} (hp : p ≠ 0) :
    ∃ y : Set.range u → ℂ, Function.Injective y ∧ MvPolynomial.eval y p ≠ 0 ∧
      TransitiveWeights k (y ∘ slot u) ∧
      ∀ m, (Marked.vectors (y ∘ slot u) (· = m)).card = weightBound (y ∘ slot u) m := by
  letI := (Set.finite_range u).fintype
  obtain ⟨y,hy,hb,hr,hp⟩ := (degrees_of_weights hk).dense
    (x := fun z : Set.range u ↦ z.val) Subtype.val_injective hp
  exact ⟨y,hy,hp,transitive_of_labels hy hb,count_of_labels hu hy hr⟩

end FiniteHilbert.BinaryForms
