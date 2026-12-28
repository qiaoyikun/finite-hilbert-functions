import FiniteHilbert.CyclicCoefficients
import FiniteHilbert.InitialCount
import FiniteHilbert.CubicEvaluation
import FiniteHilbert.PairCriterion
import FiniteHilbert.CubicSavings

/-!
# Three evaluations of the cubic eigenspace bound
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

theorem cyclic_bound {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) (t : ℂ)
    (hn : finrank ℂ V ≤ n) : Bounds A t (chosen n).card := by
  obtain ⟨v,hv⟩ := cyclic h
  let f : ↥(chosen n) → Triple V :=
    fun p ↦ (v,chain A v p.val.1.val,chain A v p.val.2.val)
  refine ⟨Set.range f,Set.finite_range _,?_,fun C hc ↦ C.controls hv hn ?_⟩
  · simpa only [Fintype.card_coe] using range_size f
  intro p hp
  exact hc _ (Set.mem_range_self ⟨p,hp⟩)

variable {T : Square (embDim H)} (hd : lastDegree H = 3) {h : 2 ≤ lastDegree H}
include hd

theorem small_test (hn : 4 ≤ embDim H) (hn' : embDim H < 6)
    (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t : ℂ) :
    embDim H ^ 2 + finrank ℂ ((induced h T).eigenspace t) ≤ monomialCount (embDim H) 3 := by
  have hm := eigenspace_size hd (hd' := h) (cyclic_bound hc t
    (n := embDim H) (by rw [Module.finrank_pi,Fintype.card_fin]))
  refine (Nat.add_le_add_left hm _).trans ?_
  rcases show embDim H = 4 ∨ embDim H = 5 by omega with e|e
  · rw [e,chosen_small.1]
    exact le_rfl
  rw [e,chosen_small.2]
  decide

theorem three_test (hn : 6 ≤ embDim H) (hm : HasPlane (letters T) 3) (t : ℂ) :
    embDim H ^ 2 + finrank ℂ ((induced h T).eigenspace t) ≤ monomialCount (embDim H) 3 := by
  obtain ⟨U,hu,hU⟩ := hm
  have he := hu.controls t
  dsimp only at he
  rw [Module.finrank_pi,Fintype.card_fin,hU,three_sizes.1,three_sizes.2] at he
  have hb := eigenspace_size hd (hd' := h) he
  have := three_saving hn
  omega

theorem two_test (hn : 4 ≤ embDim H) (hm : HasPlane (letters T) 2) (t : ℂ)
    {a : ℂ} (ha : 2 ≤ finrank ℂ ((letters T).eigenspace a))
    (hr : embDim H < 6 ∨ embDim H ≤ finrank ℂ ((letters T).eigenspace a) + 2) :
    embDim H ^ 2 + 1 + finrank ℂ ((induced h T).eigenspace t) ≤
      finrank ℂ ((letters T).eigenspace a)^2 + monomialCount (embDim H) 3 := by
  obtain ⟨U,hu,hU⟩ := hm
  have he := hu.controls t
  dsimp only at he
  rw [Module.finrank_pi,Fintype.card_fin,hU,two_sizes.1,two_sizes.2,one_mul] at he
  exact (Nat.add_le_add_left (eigenspace_size hd he) _).trans (two_saving hn ha hr)

end FiniteHilbert.Terminal.Cubic
