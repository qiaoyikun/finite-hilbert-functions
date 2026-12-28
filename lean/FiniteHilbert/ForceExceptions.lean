import FiniteHilbert.ExceptionalLevel
import FiniteHilbert.ProfileDepth

/-! Forcing every exceptional vertex of maximal dimension by comparing lower sets. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Diagrams
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} {S : Set (Classes H)} {m n : ℕ}
variable (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)

variable {x : Classes H}

theorem hit_ordinary {g : Fin m → Classes H} (hf : (exceptionalTop H).Finite)
    (hb : (exceptionalTop H).ncard < m) (hi : Function.Injective g)
    (hg : ∀ i, g i ∈ topLevel H) : ∃ i, g i ∈ regular H := by
  by_contra! hx
  exact hb.not_ge (count_le hi hf fun i ↦ ⟨hg i,hx i⟩)

include h hp

theorem level_sample (ht : Tests S n) :
    ∃ g : Fin n → Classes H, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
      ∀ i, g i ∈ topLevel H := by
  obtain ⟨f,hi,hf⟩ := pick_many (h.infinite_regular hp) n
  obtain ⟨g,hg,hj⟩ := ht.levels le_rfl hi (fun i ↦ top_iff_law.mp (hf i).2)
  exact ⟨_,Subtype.val_injective.comp hg,fun i ↦ (g i).property,fun i ↦ top_iff_law.mpr (hj i)⟩

theorem ordinary_exists (ht : Tests S n) (hn : (exceptionalTop H).ncard < n) :
    ∃ x ∈ S, x ∈ regular H := by
  obtain ⟨g,hg,hs,hl⟩ := h.level_sample hp ht
  obtain ⟨i,hi⟩ := hit_ordinary (h.finite_exceptionalTop hp) hn hg hl
  exact ⟨_,hs i,hi⟩

theorem other_cones (hx : x ∈ topLevel H) (hm : m ≤ (exceptionalTop H).ncard) :
    ∃ f : Fin m → Classes H, Function.Injective f ∧
      (∀ i, orbitDimension (f i) = maxFiber H + offset H) ∧
      ∀ i, Set.Iio x ≠ Set.Iio (f i) := by
  by_cases hr : x ∈ regular H
  · obtain ⟨f,hi,hf⟩ := pick (h.finite_exceptionalTop hp) hm
    exact ⟨f,hi,fun i ↦ top_iff_law.mp (hf i).1,fun i he ↦
      (hf i).2 ((regular_cone hr (hf i).1).mpr he.symm)⟩
  obtain ⟨f,hi,hf⟩ := pick_many (h.infinite_regular hp) m
  exact ⟨f,hi,fun i ↦ top_iff_law.mp (hf i).2,fun i he ↦ hr ((regular_cone (hf i) hx).mpr he)⟩

theorem fill_top (ht : Tests S n) (hn : (exceptionalTop H).ncard + 2 ≤ n) :
    exceptionalTop H ⊆ S := by
  obtain ⟨x,hx,hr⟩ := h.ordinary_exists hp ht (by omega)
  obtain ⟨g,hg,hs,hl,he⟩ :=
    ht.avoid hn (fun _ hu ↦ h.other_cones hp (top_iff_law.mpr hu) le_rfl) hx (top_iff_law.mp hr.2)
  have h₀ (i) : g i ∈ exceptionalTop H := by
    refine ⟨top_iff_law.mpr (hl i),fun hf ↦ he i (fun z _ ↦ ?_)⟩
    exact Set.ext_iff.mp ((regular_cone hf hr.2).mp hr) z
  rw [← count_full hg (h.finite_exceptionalTop hp) h₀ le_rfl]
  exact Set.range_subset_iff.mpr hs

theorem fill_irregular (ht : Tests S n) (hs : smallLevels H n)
    (hn : (exceptionalTop H).ncard + 2 ≤ n) : (regular H)ᶜ ⊆ S := by
  intro x hx
  by_cases ha : x ∈ topLevel H
  · exact h.fill_top hp ht hn ⟨ha,hx⟩
  exact h.fill_lower hp ht hs ha

end FiniteHilbert.Terminal.Shape
