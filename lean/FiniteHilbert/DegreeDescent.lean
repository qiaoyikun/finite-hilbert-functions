import FiniteHilbert.RationalEntryTest
import FiniteHilbert.UnmarkedSimple

/-! Exactly the odd degrees and the degrees at most five give
universal descent in the two terminal binary diagrams over real subfields. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex
open scoped Classical

theorem small_or_odd (hd : 2 ≤ d) (h : d ≤ 5 ∨ Odd d)
    {A : Classes (relations d)} (hL : moduliField k A ≤ L) :
    HasForm L A ∧ HasForm L ((duality hd).dual A) := by
  obtain ⟨u,rfl⟩ := (relationDiagram hd).onto A
  rcases h with hs|ho
  · by_cases he : distinct u ≤ 4
    · exact descends hL ((bound_one u).mpr (.inl he))
    have hd' : d = 5 := by have := distinct_le u; omega
    exact odd_degree hL (by rw [hd']; decide)
  exact odd_degree hL ho

theorem even_counterexample (hd : 2 ≤ d) (hs : 6 ≤ d) (he : Even d) :
    ∃ v, distinct v = d ∧
      (∀ k : Subfield ℂ, k ≤ realBase → QuadraticExample k hd v) ∧
      ¬ HasForm ℝ ((relationDiagram hd).map v) ∧ ¬ HasForm ℝ ((outputDiagram hd).map v) := by
  let u : Vec d := fun i ↦ i.val
  have hi : Function.Injective u := fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
  have h1 := simple_bound hi (by omega)
  rw [if_pos he,unmarkedBound] at h1
  have h2 : 5 ≤ distinct u ∧ EvenWeights u := by
    by_contra hn
    rw [if_neg hn] at h1
    contradiction
  obtain ⟨v,hv,hq,hn⟩ := universal_example hd h2.1 h2.2
  exact ⟨v,hv.profile.1.symm.trans (simple_support hi),hq,hn⟩

theorem relations_descend_iff (hd : 2 ≤ d) (hk : k ≤ realBase) :
    (∀ A : Classes (relations d), HasForm (moduliField k A) A) ↔ d ≤ 5 ∨ Odd d := by
  constructor
  · intro ha
    by_contra! hn
    obtain ⟨v,_,hv,hr,_⟩ := even_counterexample hd hn.1 (Nat.not_odd_iff_even.mp hn.2)
    have h := ha ((relationDiagram hd).map v)
    rw [(hv k hk).moduli] at h
    exact hr ((fieldRange_iff ℝ).mpr (h.mono hk))
  exact fun h A ↦ (small_or_odd hd h (k := k) (A := A) le_rfl).1

theorem outputs_descend_iff (hd : 2 ≤ d) (hk : k ≤ realBase) :
    (∀ C : Classes (outputs d), HasForm (moduliField k C) C) ↔ d ≤ 5 ∨ Odd d := by
  rw [← relations_descend_iff hd hk]
  constructor
  · intro h A
    have hf := h ((duality hd).dual A)
    rw [moduli_eq hd,(duality hd).dual_form_iff] at hf
    exact hf
  intro h C
  obtain ⟨A,rfl⟩ := (duality hd).dualEquiv.surjective C
  change HasForm (moduliField k ((duality hd).dual A)) ((duality hd).dual A)
  rw [moduli_eq hd,(duality hd).dual_form_iff]
  exact h _

end FiniteHilbert.BinaryForms.Ordered
