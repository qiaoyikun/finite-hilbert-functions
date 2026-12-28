import FiniteHilbert.QuaternaryProbes

/-! In particular, no loss of witnesses on restriction can save a fixed class. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

theorem Panel.below_top : (topLevel H)ᶜ = P.fixedSet \ {P.labels (.core 0)} := by
  rw [← P.irregular,← P.single,Shape.exceptionalTop]
  ext x
  have h : x ∈ Shape.regular H → x ∈ topLevel H := fun a ↦ a.2
  simp only [Set.mem_compl_iff,Set.mem_diff]
  tauto

theorem Panel.twenty (P : Panel H) : (topLevel H)ᶜ.ncard = 20 := by
  have ht : P.labels (.core 0) ∈ P.fixedSet := ⟨0,rfl⟩
  rw [P.below_top,Set.ncard_diff_singleton_of_mem ht,P.count]

include P in
theorem Panel.lower_required (ht : Tests S n) (hn : 2 ≤ n) :
    (topLevel H)ᶜ ⊆ S := by
  intro x hx
  have h := Shape.same_level_lower hx
  have hf := (P.terminal.smaller_finite P.one).subset h
  have hl : ∀ z : Classes H, orbitDimension z = orbitDimension x → ∃ i, z = P.labels (.core i) :=
    fun z hz ↦ (P.fixed_iff _).mp ((P.below_top ▸ h hz : z ∈ P.fixedSet \ _).1)
  refine ht.force_level hn (testLabels H) hf ?_ (show orbitDimension x = _ from rfl)
  intro y hy z hz he
  obtain ⟨i,rfl⟩ := hl y hy
  obtain ⟨j,rfl⟩ := hl z hz
  have hij := P.recover i j (Eq.trans hy (Eq.symm hz)) he
  rw [hij]

include P in
theorem Panel.full_probes (hs : (topLevel H)ᶜ ⊆ S) (x : Classes H) :
    probes (testLabels H) S x = probes (testLabels H) Set.univ x := by
  funext l
  apply propext
  constructor
  · exact fun ⟨y,_,hy,h⟩ ↦ ⟨y,Set.mem_univ _,hy,h⟩
  rintro ⟨y,_,he,h⟩
  refine ⟨y,hs ?_,he,h⟩
  obtain ⟨v,rfl⟩ := P.labels.surjective y
  rw [Set.mem_compl_iff,P.top]
  rw [P.orbit,testLabels,add_left_inj] at he
  exact he ▸ (levels_lt l).ne

theorem Panel.fixed_required (ht : Tests S n) (hn : 2 ≤ n) :
    P.fixedSet ⊆ S := by
  have hs := P.lower_required ht hn
  have ht₀ : P.labels (.core 0) ∈ S := by
    obtain ⟨y,hy,he,hb⟩ := ht.probes hn (testLabels H) (P.labels (.core 0))
    obtain ⟨v,rfl⟩ := P.labels.surjective y
    rw [P.full_probes hs] at hb
    cases v with
    | core i =>
      rw [P.recover i 0 he hb] at hy
      exact hy
    | moving t =>
      have hh := (P.distinguish t).1
      rw [hb] at hh
      exact ((P.distinguish t).2 hh).elim
  rw [P.below_top] at hs
  intro x hx
  by_cases he : x = P.labels (.core 0)
  · exact he.symm ▸ ht₀
  exact hs ⟨hx,he⟩

end FiniteHilbert.Segre.Four
