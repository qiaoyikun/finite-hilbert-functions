import FiniteHilbert.MonomialDegree

/-!
# Elementary substitutions and their two highest terms

In a monomial algebra replace X j by X i + X j for i < j. The coefficient
of the original word is one. The coefficient of a word obtained by one
replacement is the exponent of X j.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial

variable {n d e : ℕ} {i j : Fin n} {β : Law d}

private theorem digits_empty (b n : ℕ) :
    Nat.ofDigits b (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Nat.ofDigits_cons,ih,mul_zero,zero_add]

theorem digits_letter (e : ℕ) (i : Fin n) : digits e {i} = (e+2)^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp [digits,List.ofFn_succ,Nat.ofDigits_cons,Multiset.count_singleton,digits_empty]
    | succ i =>
      rw [digits,List.ofFn_succ,Nat.ofDigits_cons]
      have ht : (fun k : Fin n ↦ ({i.succ} : Word (n+1)).count k.succ) =
          (fun k ↦ ({i} : Word n).count k) := by
        funext k
        simp [Multiset.count_singleton]
      rw [ht,show ({i.succ} : Word (n+1)).count 0 = 0 by simp [Ne.symm (Fin.succ_ne_zero _)],
        zero_add,Fin.val_succ,pow_succ']
      exact congrArg ((e+2) * ·) (ih i)

theorem letter_strict (e : ℕ) (h : i < j) : weight e {i} < weight e {j} := by
  rw [weight,weight,digits_letter,digits_letter,Multiset.card_singleton,Multiset.card_singleton]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) h) _

theorem weight_rep (e r : ℕ) (i : Fin n) :
    weight e (Multiset.replicate r i) = r * weight e {i} := by
  induction r with
  | zero => simp [weight,digits,digits_empty]
  | succ r ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,weight_add,ih,Nat.succ_mul,add_comm]

theorem mon_rep (r : ℕ) (i : Fin n) :
    mon (Multiset.replicate r i) = MvPolynomial.X i ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,mon_add,mon_letter,ih,pow_succ']

theorem split_word (j : Fin n) (w : Word n) :
    ∃ r : ℕ, ∃ v : Word n, j ∉ v ∧ w = Multiset.replicate r j + v := by
  obtain ⟨v,he⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.le_count_iff_replicate_le.mp (le_refl (w.count j)))
  refine ⟨_,v,?_,he⟩
  have h := congrArg (Multiset.count j) he
  rw [Multiset.count_add,Multiset.count_replicate_self] at h
  exact Multiset.count_eq_zero.mp (by omega)

namespace Shear

open MvPolynomial

def subst (i j : Fin n) : Poly n →ₐ[ℂ] Poly n :=
  aeval fun k ↦ if k = j then MvPolynomial.X i + MvPolynomial.X j else MvPolynomial.X k

@[simp] theorem subst_X (k : Fin n) :
    subst i j (MvPolynomial.X k) =
      if k = j then MvPolynomial.X i + MvPolynomial.X j else MvPolynomial.X k :=
  aeval_X _ _

theorem constant_zero (i j : Fin n) {w : Word n} (hw : w ≠ 0) :
    constantCoeff (subst i j (mon w)) = 0 := by
  obtain ⟨l,hl⟩ := Multiset.exists_mem_of_ne_zero hw
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hl
  rw [← Multiset.singleton_add,mon_add,mon_letter,map_mul,map_mul,subst_X]
  split <;> simp

theorem fixed {v : Word n} (hv : j ∉ v) : subst i j (mon v) = mon v := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a v ih =>
    simp only [Multiset.mem_cons,not_or] at hv
    rw [← Multiset.singleton_add,mon_add,map_mul,ih hv.2,mon_letter,subst_X,if_neg (Ne.symm hv.1)]

def change (i j : Fin n) (r k : ℕ) (v : Word n) :=
  Multiset.replicate k i + Multiset.replicate (r-k) j + v

theorem expand (i : Fin n) (r : ℕ) {v : Word n} (hv : j ∉ v) :
    subst i j (mon (Multiset.replicate r j + v)) =
      ∑ k ∈ Finset.range (r+1), (r.choose k : ℂ) • mon (change i j r k v) := by
  rw [mon_add,map_mul,fixed hv,mon_rep,map_pow,subst_X,if_pos rfl,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [change,mon_add,mon_add,mon_rep,mon_rep,Algebra.smul_def,map_natCast]
  ring

theorem change_zero (r : ℕ) (v : Word n) :
    change i j r 0 v = Multiset.replicate r j + v := by simp [change]

theorem weight_change {r k : ℕ} (h : i < j) (hk : k ≤ r) (v : Word n) (e : ℕ) :
    weight e (change i j r k v) + k * (weight e {j} - weight e {i}) =
      weight e (Multiset.replicate r j + v) := by
  rw [change,weight_add,weight_add,weight_rep,weight_rep,weight_add,weight_rep,
    Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_left k (letter_strict e h).le
  have := Nat.mul_le_mul_right (weight e {j}) hk
  omega


theorem coeff_expand (i : Fin n) (r : ℕ) {v : Word n} (hv : j ∉ v) (z : Word n) :
    MvPolynomial.coeff z.toFinsupp (subst i j (mon (Multiset.replicate r j + v))) =
      ∑ k ∈ Finset.range (r+1),
        if change i j r k v = z then (r.choose k : ℂ) else 0 := by
  rw [expand i _ hv,coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coeff_smul,mon,coeff_monomial,Multiset.toFinsupp.injective.eq_iff,smul_eq_mul]
  split <;> simp

theorem change_injective {r k l : ℕ} {v : Word n} (h : i < j) (hk : k ≤ r) (hl : l ≤ r)
    (he : change i j r k v = change i j r l v) : k = l := by
  have hu := weight_change h hk v 0
  rw [he] at hu
  have hm := Nat.add_left_cancel (hu.trans (weight_change h hl v 0).symm)
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (letter_strict 0 h)) hm

theorem single {r k : ℕ} {v : Word n} (h : i < j) (hk : k ≤ r) (hv : j ∉ v) :
    MvPolynomial.coeff (change i j r k v).toFinsupp
      (subst i j (mon (Multiset.replicate r j + v))) = (r.choose k : ℂ) := by
  rw [coeff_expand i r hv,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)),
    if_pos rfl]
  intro l hl hn
  exact if_neg fun he ↦ hn (change_injective h (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hk he)

theorem leading {w z : Word n} (h : i < j) (hz : weight e w ≤ weight e z) :
    MvPolynomial.coeff z.toFinsupp (subst i j (mon w)) = if w = z then 1 else 0 := by
  obtain ⟨r,v,hv,rfl⟩ := split_word j w
  rw [coeff_expand i r hv,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),
    change_zero,Nat.choose_zero_right,Nat.cast_one]
  intro k hk hn
  apply if_neg
  intro he
  have ha := weight_change h (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) v e
  rw [he] at ha
  have hb := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.sub_pos_of_lt (letter_strict e h))
  omega

theorem first_change (h : i < j) (w : Word n) :
    MvPolynomial.coeff ({i}+w : Word n).toFinsupp
      (subst i j (mon ({j}+w))) = ((w.count j + 1 : ℕ) : ℂ) := by
  obtain ⟨r,v,hv,rfl⟩ := split_word j w
  have he : change i j (r+1) 1 v = {i} + (Multiset.replicate r j + v) := by
    rw [change,Multiset.replicate_one,Nat.add_sub_cancel,add_assoc]
  have ht := single h (show 1 ≤ r+1 by omega) hv
  rw [he,Nat.choose_one_right,Multiset.replicate_succ,← Multiset.singleton_add,add_assoc] at ht
  rw [Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr hv,add_zero]
  exact ht

end Shear
end FiniteHilbert.Monomial
