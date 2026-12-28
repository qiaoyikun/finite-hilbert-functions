import FiniteHilbert.TerminalOneField
import FiniteHilbert.ElementaryFinite
import FiniteHilbert.DiagramProfile
import FiniteHilbert.SplitElementary

/-!
# Elementary subdiagrams in terminal modality one

The language names the order, the Hasse arrows and each orbit dimension.
Its elementary substructures are precisely the infinite subsets containing
the finite labelled remainder.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
variable {x y : Classes H}
include h hp
open FiniteHilbert.Diagrams FiniteHilbert.BinaryForms

omit h hp in
theorem regular_iff (hy : y ∈ regular H) :
    x ∈ regular H ↔ orbitDimension x = orbitDimension y ∧ Set.Iio x = Set.Iio y := by
  have ht (z : Classes H) : z ∈ topLevel H ↔ orbitDimension z = maxFiber H + offset H := by
    rw [topLevel_eq]
    exact Iff.rfl
  rw [(ht _).mp hy.2,← ht,hy.1.2]
  exact ⟨fun hx ↦ ⟨hx.2,hx.1.2⟩,fun hx ↦ ⟨⟨topLevel_maximal hx.1,hx.2⟩,hx.1⟩⟩

omit h hp in
theorem regular_twins (hx : x ∈ regular H) (hy : y ∈ regular H) : Twins x y :=
  ⟨fun _ ↦ (common_iff hx.1).trans (common_iff hy.1).symm,
    fun _ ↦ iff_of_false (no_above hx.1 _) (no_above hy.1 _),
    ((regular_iff hy).mp hx).1⟩

theorem one_elementary (hi : S.Infinite) (hs : (regular H)ᶜ ⊆ S) :
    (subdiagram S).IsElementary := by
  apply FirstOrder.Language.Substructure.isElementary_of_exists
  intro n p t a ha
  by_cases hn : a ∈ S
  · exact ⟨⟨a,hn⟩,ha⟩
  let v := Subtype.val ∘ t
  have hm : a ∈ regular H := by_contra fun h' ↦ hn (hs h')
  have hne : a ∉ Set.range v := by
    rintro ⟨i,rfl⟩
    exact hn (t i).property
  obtain ⟨b,hb,hb'⟩ :=
    (hi.diff ((h.finite_irregular hp).union (Set.finite_range v))).nonempty
  have hr : b ∈ regular H := by_contra fun hh ↦ hb' (.inl hh)
  exact ⟨⟨b,hb⟩,((regular_twins hm hr).replace p v hne
    (fun h' ↦ hb' (.inr h'))).mpr ha⟩

theorem elementary_iff : (subdiagram S).IsElementary ↔
    S.Infinite ∧ (regular H)ᶜ ⊆ S := by
  refine ⟨fun he ↦ ?_,fun hs ↦ h.one_elementary hp hs.1 hs.2⟩
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun hf ↦ hp.not_lt (h.finite_iff.mp hf)
  have hi : S.Infinite := infinite_elementary he
  obtain ⟨y,hy,hn⟩ := (hi.diff (h.finite_irregular hp)).nonempty
  have ht : y ∈ regular H := not_not.mp hn
  refine ⟨hi,finite_solutions he (profileFormula (orbitDimension y)).not
    (fun _ ↦ ⟨y,hy⟩) ?_ ((h.finite_irregular hp).subset Set.inter_subset_left)⟩
  intro x
  exact ((regular_iff (x := x) ht).trans (profile_realize _).symm).not

theorem models_elementary (k : Subfield ℂ) :
    (subdiagram {a : Classes H | Descent.HasForm k a}).IsElementary ↔
      ∀ a : Classes H, a ∉ regular H → Descent.HasForm k a := by
  rw [h.elementary_iff hp]
  have he := (h.regular_models hp k).some
  have hi : {a : Classes H | a ∈ regular H ∧ Descent.HasForm k a}.Infinite :=
    Set.infinite_coe_iff.mp (he.infinite_iff.mpr inferInstance)
  exact ⟨fun hh _ ha ↦ hh.2 ha,fun hf ↦ ⟨hi.mono fun _ ha ↦ ha.2,fun _ ha ↦ hf _ ha⟩⟩

/-- A finite extension works simultaneously for all intermediate
subdiagrams containing its models. -/
theorem elementary_field (k : Subfield ℂ) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∀ S : Set (Classes H), {a | Descent.HasForm E a} ⊆ S → (subdiagram S).IsElementary := by
  obtain ⟨E,hE,he⟩ := h.irregular_field hp k
  have hi := (h.elementary_iff hp).mp ((h.models_elementary hp E.toSubfield).mpr he)
  exact ⟨E,hE,fun _ hs ↦ h.one_elementary hp (hi.1.mono hs) (hi.2.trans hs)⟩

end FiniteHilbert.Terminal.Shape
