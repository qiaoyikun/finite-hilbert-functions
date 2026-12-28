import FiniteHilbert.FlowCoordinates
import FiniteHilbert.FlowTwist
import FiniteHilbert.FreshMatrix

/-!
# Fields of definition of solutions

Over the entries of the two matrices, the dimension of the solution
space bounds the extra parameters needed for any one solution.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

variable {T : Square n} {B : Square r}

theorem range_size {ι : Type} [Fintype ι] (z : ι → ℂ) :
    (Set.range z).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set ι).Finite)).trans
    (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])

theorem entries_size (T : Square n) : (entries T).ncard ≤ n^2 := by
  simpa only [entries,Fintype.card_prod,Fintype.card_fin,sq] using
    range_size (Function.uncurry T)

theorem solution_parameters {f : Fin r → Forms n d}
    (hf : f ∈ solutions (fieldMap _ T) B d) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ finrank ℂ (solutions (fieldMap _ T) B d) ∧
      ∀ K : Subfield ℂ, entries T ∪ entries B ∪ Z ⊆ K →
        ∀ i m, MvPolynomial.coeff m (f i).val ∈ K := by
  obtain ⟨j,hj⟩ := coefficients_determine (solutions (fieldMap _ T) B d)
  let z := fun i ↦ tupleCoeffs n d r f (j i)
  refine ⟨Set.range z,Set.finite_range z,by simpa using range_size z,?_⟩
  intro K hk i m
  apply fixed_iff_mem.mp
  intro σ hσ
  have ht (u v) : σ (T u v) = T u v :=
    hσ.1 _ (hk (.inl (.inl ⟨(u,v),rfl⟩)))
  have hb (u v) : σ (B u v) = B u v :=
    hσ.1 _ (hk (.inl (.inr ⟨(u,v),rfl⟩)))
  have he : (fun l ↦ conjugate σ (f l)) = f := by
    refine hj _ (conjugate_solution σ ht hb hf) _ hf fun l ↦ ?_
    exact (MvPolynomial.coeff_map σ.toRingHom (f (j l).1).val (j l).2.val).trans
      (hσ.1 _ (hk (.inr (Set.mem_range_self l))))
  exact (MvPolynomial.coeff_map σ.toRingHom (f i).val m).symm.trans
    (congrArg (fun g : Fin r → Forms n d ↦ MvPolynomial.coeff m (g i).val) he)

end FiniteHilbert.Terminal.Flow
