import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin

/-!
# A polynomial encoding of finite sets of vectors

The inner indeterminate records coordinates in a fixed order. The outer
indeterminate records the vectors without choosing an order on them.
-/

noncomputable section
open Polynomial
namespace FiniteHilbert.Codes

variable {K L : Type*} [Field K] [Field L] {ι : Type} [Fintype ι]

def pos (i : ι) : ℕ := (Fintype.equivFin ι i).val

theorem pos_inj : Function.Injective (pos (ι := ι)) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

def vector (x : ι → K) : K[X] := ∑ i, C (x i) * X ^ pos i

@[simp] theorem coeff_vector (x : ι → K) (i : ι) :
    (vector x).coeff (pos i) = x i := by
  rw [vector,finset_sum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (coeff_C_mul_X_pow _ _ _).trans (if_pos rfl)
  intro j _ hj
  exact (coeff_C_mul_X_pow _ _ _).trans (if_neg (fun h ↦ hj (pos_inj h.symm)))

theorem vector_injective : Function.Injective (vector (ι := ι) (K := K)) := by
  intro x y h
  exact funext fun i ↦ by simpa using congrArg (fun p : K[X] ↦ p.coeff (pos i)) h

theorem map_vector (σ : K →+* L) (x : ι → K) :
    (vector x).map σ = vector (σ ∘ x) := by
  simp [vector,Polynomial.map_sum]

def pack (s : Finset (ι → K)) : K[X][X] := ∏ x ∈ s, (X - C (vector x))

theorem pack_monic (s : Finset (ι → K)) : (pack s).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem pack_degree (s : Finset (ι → K)) : (pack s).natDegree = s.card := by
  rw [pack,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem pack_root (s : Finset (ι → K)) (x : ι → K) :
    (pack s).eval (vector x) = 0 ↔ x ∈ s := by
  simp [pack,Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,vector_injective.eq_iff]

theorem pack_injective : Function.Injective (pack (ι := ι) (K := K)) := by
  intro s t h
  ext x
  rw [← pack_root,← pack_root,h]


theorem vector_degree (x : ι → K) : (vector x).natDegree ≤ Fintype.card ι - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Fintype.equivFin ι i).isLt)

theorem inner_degree (s : Finset (ι → K)) (j : ℕ) :
    ((pack s).coeff j).natDegree ≤ s.card * (Fintype.card ι - 1) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [pack,Finset.prod_empty,coeff_one]
    split <;> simp
  | @insert x s hx ih =>
    rw [show pack (insert x s) = pack s * (X - C (vector x)) by
      rw [pack,Finset.prod_insert hx,mul_comm,pack],Finset.card_insert_of_notMem hx,
      Nat.add_mul,one_mul,mul_sub,coeff_sub,coeff_mul_C]
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (natDegree_mul_le.trans (Nat.add_le_add (ih _) (vector_degree _)))
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact (ih j).trans (Nat.le_add_right _ _)

def mapVector (σ : K →+* L) : (ι → K) ↪ (ι → L) :=
  ⟨fun x ↦ σ ∘ x, fun _ _ h ↦ funext fun i ↦ σ.injective (congrFun h i)⟩

theorem pack_map (σ : K →+* L) (s : Finset (ι → K)) :
    (pack s).map (mapRingHom σ) = pack (s.map (mapVector σ)) := by
  rw [pack,pack,Polynomial.map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact congrArg (fun p : L[X] ↦ X - C p) (map_vector σ i)

end FiniteHilbert.Codes
