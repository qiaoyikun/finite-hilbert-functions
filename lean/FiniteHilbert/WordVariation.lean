import FiniteHilbert.MonomialRealization
import FiniteHilbert.DerivationDimension

/-!
# Differentiating monomials in a monomial quotient

For any generator image, evaluate the Leibniz rule on words before
trying to descend it to the quotient. The formula uses the multiplicity
of one letter and one deletion, including repeated letters.
-/

open HilbertModality
namespace FiniteHilbert.Monomial
variable {n e d : ℕ} {β : Law d}

abbrev obstructs (D : Finset (Word n)) (i : Fin n) (u : Word n) : Prop :=
  ∃ t ∈ D, {i} + t ∉ D ∧ u + t ∈ D

def obstructions (D : Finset (Word n)) : Finset (Fin n × Word n) :=
  (Finset.univ ×ˢ D.erase 0).filter (fun p ↦ obstructs D p.1 p.2)

noncomputable section
namespace Table
variable (T : Table n e β)

def variation (p : Fin n × Fin d) (w : Word n) : Vec d :=
  ((w.count p.1 : ℕ) : ℂ) • T.mark (T.label p.2 + w.erase p.1)

theorem variation_letter (i : Fin n) (j : Fin d) (k : Fin n) :
    T.variation (i,j) {k} = if i = k then basisVector j else 0 := by
  by_cases h : i = k
  · subst i
    simp [variation]
  simp [variation,h,Multiset.count_singleton]

theorem variation_product (p : Fin n × Fin d) {u v : Word n} (hu : u ≠ 0) (hv : v ≠ 0) :
    T.variation p (u+v) =
      β (T.variation p u) (T.mark v) + β (T.mark u) (T.variation p v) := by
  have hn (w : Word n) : T.label p.2 + w ≠ 0 :=
    fun h ↦ T.ne_zero p.2 (add_eq_zero.mp h).1
  rw [variation,Multiset.count_add,Nat.cast_add,add_smul]
  congr 1
  · rw [variation,map_smul,LinearMap.smul_apply,← T.mark_mul _ _ (hn _) hv]
    by_cases h : p.1 ∈ u
    · rw [Multiset.erase_add_left_pos _ h,add_assoc]
    rw [Multiset.count_eq_zero.mpr h,Nat.cast_zero,zero_smul,zero_smul]
  rw [variation,map_smul,← T.mark_mul _ _ hu (hn _)]
  by_cases h : p.1 ∈ v
  · rw [Multiset.erase_add_right_pos _ h,add_left_comm (T.label _)]
  rw [Multiset.count_eq_zero.mpr h,Nat.cast_zero,zero_smul,zero_smul]

def differentiate (a : Fin n × Fin d → ℂ) (w : Word n) : Vec d :=
  ∑ p, a p • T.variation p w

theorem differentiate_letter (a : Fin n × Fin d → ℂ) (i : Fin n) :
    T.differentiate a {i} = fun j ↦ a (i,j) := by
  rw [differentiate,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [variation_letter,if_true]
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (fun j ↦ a (i,j))
  intro k _ hk
  simp [variation_letter,hk]

theorem differentiate_product (a : Fin n × Fin d → ℂ) {u v : Word n}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    T.differentiate a (u+v) =
      β (T.differentiate a u) (T.mark v) + β (T.mark u) (T.differentiate a v) := by
  simp only [differentiate,T.variation_product _ hu hv,smul_add,Finset.sum_add_distrib,
    map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]

def images (D : lawDerivations β) (p : Fin n × Fin d) : ℂ :=
  D.val (T.mark {p.1}) p.2

theorem on_words (D : lawDerivations β) (w : Word n) :
    D.val (T.mark w) = T.differentiate (T.images D) w := by
  induction w using Multiset.induction_on with
  | empty =>
    rw [T.mark_zero (fun ⟨i,h⟩ ↦ T.ne_zero i h)]
    simp [differentiate,variation]
  | cons i v ih =>
    by_cases hv : v = 0
    · subst v
      rw [← Multiset.singleton_add,add_zero,differentiate_letter]
      rfl
    have hi : ({i} : Word n) ≠ 0 := Multiset.singleton_ne_zero i
    rw [← Multiset.singleton_add,T.mark_mul _ _ hi hv,
      (mem_lawDerivations _ _).mp D.property,T.differentiate_product _ hi hv,
      T.differentiate_letter,ih]
    rfl

theorem images_injective : Function.Injective T.images := by
  intro D E he
  apply Subtype.ext
  apply (Pi.basisFun ℂ (Fin d)).ext
  intro j
  have h : D.val (T.mark (T.label j)) = E.val (T.mark (T.label j)) := by
    rw [T.on_words,T.on_words,he]
  simpa only [T.mark_label,Pi.basisFun_apply,basisVector] using h

end Table
end
end FiniteHilbert.Monomial
