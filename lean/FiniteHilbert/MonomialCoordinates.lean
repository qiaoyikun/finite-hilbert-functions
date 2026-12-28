import FiniteHilbert.MonomialStabilizer
import FiniteHilbert.Quadrics

/-! Coordinates of monomial subspaces and of squares. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n : ℕ}

theorem supported_span (I : Finset (Sym2 (Fin n))) :
    Supported (Submodule.span ℂ (basis n '' (↑I : Set _))) I := by
  intro z
  constructor
  · intro hz p hp
    have he : Submodule.span ℂ (basis n '' (↑I : Set _)) ≤
        LinearMap.ker (LinearMap.proj p : Space n →ₗ[ℂ] ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨a,ha,rfl⟩
      have hne : p ≠ a := fun e ↦ hp (e.symm ▸ (show a ∈ I from ha))
      change basis n a p = 0
      simp [basis,Pi.single_apply,hne]
    exact he hz
  intro hz
  rw [← expansion z]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  by_cases hp : p ∈ I
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,hp,rfl⟩)
  rw [hz p hp,zero_smul]
  exact Submodule.zero_mem _

theorem supported_pair (p q : Sym2 (Fin n)) :
    Supported (Submodule.span ℂ {basis n p,basis n q}) {p,q} := by
  simpa only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
    using supported_span ({p,q} : Finset (Sym2 (Fin n)))

theorem product_coord (x y : Vec n) (i j : Fin n) :
    mul n x y s(i,j) = if i = j then x i * y j else x j * y i + x i * y j := by
  conv_lhs => rw [← vec_expansion y]
  rw [map_sum,Finset.sum_apply,← Finset.sum_subset (Finset.subset_univ {i,j})]
  · split_ifs with h
    · subst j
      simp [same_coord,mul_comm]
    rw [Finset.sum_pair h]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,same_coord]
    rw [Sym2.eq_swap,same_coord]
    ring
  intro a _ ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  rw [map_smul,Pi.smul_apply,other_coord _ ha.1 ha.2,smul_zero]

theorem monomial_form (p : Sym2 (Fin n)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, quad n (basis n p) x = c * mul n x x p := by
  refine Sym2.inductionOn p fun i j ↦ ?_
  by_cases h : i = j
  · exact ⟨1,one_ne_zero,fun x ↦ by rw [quad_basis,product_coord,if_pos h,one_mul]⟩
  exact ⟨1/2,by norm_num,fun x ↦ by rw [quad_basis,product_coord,if_neg h]; ring⟩

end FiniteHilbert.SymSq
