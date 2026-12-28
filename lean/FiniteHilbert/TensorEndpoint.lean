import FiniteHilbert.DoubleDual
import FiniteHilbert.GradedMultiplication

/-! Sharpness of the nonterminal condition for the actual graded product. -/

noncomputable section
open IsLocalRing
namespace FiniteHilbert
namespace PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem rank_one_of_span {d : ℕ} {a : R}
    (ha : maximalIdeal R ^ d = Ideal.span {a}) (hn : a ∉ maximalIdeal R ^ (d+1)) :
    Module.finrank (ResidueField R) (Piece R d) = 1 := by
  let v : (maximalIdeal R ^ d : Ideal R) := ⟨a,ha.ge (Ideal.subset_span rfl)⟩
  have hv : symbol R d v ≠ 0 := mt symbol_eq_zero.mp hn
  apply (finrank_eq_one_iff_of_nonzero' _ hv).mpr
  intro w
  obtain ⟨u,rfl⟩ := (show Function.Surjective (symbol R d) from Submodule.mkQ_surjective _) w
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (ha.le u.property)
  refine ⟨residue R b,?_⟩
  rw [symbol_smul]
  exact congrArg (symbol R d) (Subtype.ext hb)

theorem two_zero (y z : maximalIdeal R) :
    multiplication R 2 ((maximalIdeal R).toCotangent ∘ ![y,z]) = 0 ↔
      y.val*z.val ∈ maximalIdeal R ^ 3 := by
  rw [multiplication_apply,symbol_eq_zero]
  simp only [product,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- An isotropic vector outside the radical rules out a pure tensor. -/
theorem not_pure_of_isotropic (y z : maximalIdeal R)
    (hy : y.val*y.val ∈ maximalIdeal R ^ 3) (hyz : y.val*z.val ∉ maximalIdeal R ^ 3) :
    ¬ ∃ L w, multiplication R 2 = pureTensor L w := by
  rintro ⟨L,w,he⟩
  have hz := (two_zero y y).mpr hy
  apply hyz
  apply (two_zero y z).mp
  rw [he,pureTensor_apply,Fin.prod_univ_two] at hz ⊢
  simp only [Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hz ⊢
  rcases smul_eq_zero.mp hz with hh|rfl
  · rw [eq_zero_of_mul_self_eq_zero hh,zero_mul,zero_smul]
  exact smul_zero _

end PrincipalLayer

namespace DoubleDual
open PrincipalLayer

theorem tensor_endpoint (k : Type*) [Field k] :
    Module.finrank (ResidueField (A k)) (Piece (A k) 2) = 1 ∧
    maximalIdeal (A k) ^ 3 = ⊥ ∧
    ¬ ∃ L w, multiplication (A k) 2 = pureTensor L w := by
  have hn : w k ∉ m k ^ 3 := by rw [cube,Ideal.mem_bot]; exact w_ne_zero k
  refine ⟨rank_one_of_span (square k) hn,cube k,?_⟩
  have hu : u k ∈ m k := (mem _).mpr rfl
  have hv : v k ∈ m k := (mem _).mpr rfl
  refine not_pure_of_isotropic ⟨u k,hu⟩ ⟨v k,hv⟩ ?_ ?_
  · change u k * u k ∈ m k ^ 3
    rw [DoubleDual.product _ _ hu hu]
    simp [u]
  change u k * v k ∉ m k ^ 3
  rw [DoubleDual.product _ _ hu hv]
  simpa [u,v] using hn

end DoubleDual
end FiniteHilbert
