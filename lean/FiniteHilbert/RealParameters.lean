import FiniteHilbert.IndependentTuples
import FiniteHilbert.RealBase

/-! Independent parameters over a subfield of the complex numbers may
be chosen on the real axis, up to the full available transcendence degree. -/
noncomputable section
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {n : ℕ} {ι : Type} [Finite ι]

theorem imaginary_mem (k : Subfield ℂ) (S : Set ℂ) : Complex.I ∈ fieldOf k S := by
  rw [mem_fieldOf]
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

theorem real_outside {S : Set ℂ} (hS : S.Finite) (ha : Available k (trSize k S + 1)) :
    ∃ x ∈ realBase, x ∉ fieldOf k S := by
  obtain ⟨z,hz⟩ := (available_succ_iff hS).mp ha
  by_cases hr : (z.re : ℂ) ∈ fieldOf k S
  · refine ⟨_,⟨z.im,rfl⟩,fun hi ↦ hz ?_⟩
    rw [← Complex.re_add_im z]
    exact (fieldOf k S).add_mem hr ((fieldOf k S).mul_mem hi (imaginary_mem k S))
  exact ⟨_,⟨z.re,rfl⟩,hr⟩

theorem real_tuple (ha : Available k n) :
    ∃ x : Fin n → ℂ, Set.range x ⊆ (realBase : Set ℂ) ∧ AlgebraicIndependent k x := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,by simp,(tuple_rank_iff _ _).mp ?_⟩
    simp
  | succ n ih =>
    obtain ⟨x,hx,hi⟩ := ih (ha.mono (Nat.le_succ n))
    rw [← tuple_rank_iff] at hi
    obtain ⟨z,hz,hf⟩ := real_outside (Set.finite_range x) (by rwa [hi])
    refine ⟨Fin.cons z x,?_,(tuple_rank_iff _ _).mp ?_⟩
    · rw [Fin.range_cons]
      exact Set.insert_subset hz hx
    rw [Fin.range_cons,trSize_insert_new k (Set.finite_range x) hf,hi]

theorem real_family (ha : Available k (Nat.card ι)) :
    ∃ x : ι → ℂ, Set.range x ⊆ (realBase : Set ℂ) ∧ AlgebraicIndependent k x := by
  obtain ⟨x,hx,hi⟩ := real_tuple ha
  let e := Finite.equivFin ι
  exact ⟨x ∘ e,by rwa [e.surjective.range_comp],hi.comp e e.injective⟩

theorem family_rank (k : Subfield ℂ) (x : ι → ℂ) :
    trSize k (Set.range x) = Nat.card ι ↔ AlgebraicIndependent k x := by
  let e := Finite.equivFin ι
  rw [← e.symm.surjective.range_comp x,tuple_rank_iff]
  refine ⟨fun h ↦ ?_,fun h ↦ h.comp e.symm e.symm.injective⟩
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    using h.comp e e.injective

theorem conjugate_family {x y : ι → ℂ}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y := by
  let e := (Finite.equivFin ι).symm
  obtain ⟨σ,hs,he⟩ := conjugate_independent (hx.comp e e.injective) (hy.comp e e.injective)
  refine ⟨σ,hs,funext fun i ↦ ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

end FiniteHilbert.Parameters
