import FiniteHilbert.ProfileSentences
import FiniteHilbert.DepthCounts

/-! What a bounded-depth test sees inside the induced subdiagram. -/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {α β : Type*} {n m : ℕ}

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem agree_iff {x y : Classes H} :
    agree x y ↔ Set.Iio x = Set.Iio y := by
  change (∀ z, (z ≤ x ∧ z ≠ x ↔ z ≤ y ∧ z ≠ y)) ↔ _
  simp only [← lt_iff_le_and_ne,Set.ext_iff,Set.mem_Iio]

theorem agree_sub {x y : subdiagram S} :
    agree x y ↔ ∀ z ∈ S, z < x.val ↔ z < y.val := by
  change (∀ z : ↥S, (z.val ≤ x.val ∧ z ≠ x ↔ z.val ≤ y.val ∧ z ≠ y)) ↔ _
  have he (z : ↥S) (u : subdiagram S) : (z.val ≤ u.val ∧ z ≠ u) ↔ z.val < u.val := by
    rw [lt_iff_le_and_ne]
    exact and_congr_right' Subtype.val_injective.ne_iff.symm
  simp only [he]
  exact ⟨fun h z hz ↦ h ⟨z,hz⟩,fun h z ↦ h _ z.property⟩

theorem Tests.repetitions (ht : Tests S n) (hd : m+1 ≤ n) {f : Fin m → Classes H}
    (hi : Function.Injective f) (hl : ∀ i, orbitDimension (f i) = j)
    (he : ∀ i k, Set.Iio (f i) = Set.Iio (f k)) :
    ∃ g : Fin m → Classes H, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
      (∀ i, orbitDimension (g i) = j) ∧ ∀ i k, ∀ z ∈ S, z < g i ↔ z < g k := by
  have hh := ht (repeated j m) ((depth_repeated _ _).trans hd)
  rw [realize_repeated,realize_repeated] at hh
  obtain ⟨g,hg,hj,hs⟩ := hh.mp ⟨f,hi,hl,fun i k ↦ agree_iff.mpr (he i k)⟩
  exact ⟨_,Subtype.val_injective.comp hg,fun i ↦ (g i).property,hj,
    fun i k ↦ agree_sub.mp (hs i k)⟩

theorem Tests.avoid (ht : Tests S n) (hd : m+2 ≤ n)
    (h : ∀ x : Classes H, orbitDimension x = j →
      ∃ f : Fin m → Classes H, Function.Injective f ∧
        (∀ i, orbitDimension (f i) = j) ∧ ∀ i, Set.Iio x ≠ Set.Iio (f i))
    {x : Classes H} (hx : x ∈ S) (hl : orbitDimension x = j) :
    ∃ g : Fin m → Classes H, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
      (∀ i, orbitDimension (g i) = j) ∧ ∀ i, ¬ ∀ z ∈ S, z < x ↔ z < g i := by
  have hh := ht (alternatives j m) ((depth_alternatives _ _).trans hd)
  rw [realize_alternatives,realize_alternatives] at hh
  simp only [agree_iff] at hh
  obtain ⟨g,hg,hj,hs⟩ := hh.mp h ⟨x,hx⟩ hl
  exact ⟨_,Subtype.val_injective.comp hg,fun i ↦ (g i).property,hj,
    fun i he ↦ hs i (agree_sub.mpr he)⟩

end FiniteHilbert.Diagrams
