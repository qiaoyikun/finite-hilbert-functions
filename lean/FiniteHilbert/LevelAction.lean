import FiniteHilbert.IndependentAction
import FiniteHilbert.PieceEquation

/-! Field automorphisms preserve multiplicities. For independent support each
transposition of roots of a multiplicity factor lifts fixing the other roots. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}

theorem mem_level_iff : z ∈ level u t m ↔ ∃ i, mult u i = m ∧ sample u t i = z :=
  mem_piece

theorem level_unique (ht : Separates u t) (hm : z ∈ level u t m) (hn : z ∈ level u t n) :
    m = n := by
  obtain ⟨i,rfl,rfl⟩ := mem_level_iff.mp hm
  exact ((piece_sample (P := (· = n)) ht i).mp hn)

theorem level_action (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hs : Fixes L ∅ σ) (hz : z ∈ level u t m) : σ z ∈ level u t m := by
  unfold level
  rw [← piece_fixed hL t _ σ hs]
  exact Finset.mem_map.mpr ⟨z,hz,rfl⟩

theorem level_swap (hu : IndependentSupport k u) (ht : Separates u t)
    (ha : a ∈ level u t m) (hb : b ∈ level u t m) :
    ∃ σ, Fixes (coefficientField k u) ∅ σ ∧ ∀ i,
      σ (sample u t i) = Equiv.swap a b (sample u t i) := by
  obtain ⟨i,rfl,rfl⟩ := mem_level_iff.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_level_iff.mp hb
  obtain ⟨σ,hσ,he⟩ := hu.swap hj.symm
  refine ⟨σ,hσ,fun l ↦ ?_⟩
  have ha' : σ (u i) = u j := (congrFun he i).trans (Equiv.swap_apply_left _ _)
  have hb' : σ (u j) = u i := (congrFun he j).trans (Equiv.swap_apply_right _ _)
  by_cases hi : sample u t l = sample u t i
  · rw [hi,Equiv.swap_apply_left]
    exact sample_of_vector t (vector_of_coefficients hσ ha')
  by_cases hk : sample u t l = sample u t j
  · rw [hk,Equiv.swap_apply_right]
    exact sample_of_vector t (vector_of_coefficients hσ hb')
  rw [Equiv.swap_apply_of_ne_of_ne hi hk]
  apply sample_of_vector t
  apply vector_of_coefficients hσ
  refine (congrFun he l).trans (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
  · exact fun h ↦ hi ((separates_iff ht _ _).mpr (Marked.same_point h))
  · exact fun h ↦ hk ((separates_iff ht _ _).mpr (Marked.same_point h))

end FiniteHilbert.Moments
