import FiniteHilbert.BinaryVieta

/-! Unordered finite roots including the empty list. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

def split (u : Vec r) : ℂ[X] := ∏ i, (Polynomial.X - C (u i))

theorem split_monic (u : Vec r) : (split u).Monic := monic_prod_X_sub_C _ _

theorem split_ne (u : Vec r) : split u ≠ 0 := (split_monic u).ne_zero

@[simp] theorem split_degree (u : Vec r) : (split u).natDegree = r := by
  rw [split,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem split_eval (u : Vec r) (z : ℂ) : (split u).eval z = ∏ i, (z-u i) := by
  simp [split,eval_prod]

theorem split_perm (u : Vec r) (σ : Equiv.Perm (Fin r)) :
    split (u ∘ σ) = split u := Equiv.prod_comp σ (fun i ↦ Polynomial.X - C (u i))

theorem factorize {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ u : Vec p.natDegree, p = C p.leadingCoeff * split u := by
  have hn := leadingCoeff_ne_zero.mpr hp
  obtain ⟨u,hu⟩ := BinaryForms.factor_monic (monic_mul_leadingCoeff_inv hp)
    (natDegree_mul_C (inv_ne_zero hn))
  refine ⟨-u,?_⟩
  have he : split (-u) = p * C p.leadingCoeff⁻¹ := by
    simp [hu,split,sub_eq_add_neg]
  rw [he,mul_left_comm,← map_mul,mul_inv_cancel₀ hn,map_one,mul_one]

theorem split_eq {u v : Vec r} (h : split u = split v) :
    ∃ σ : Equiv.Perm (Fin r), u = v ∘ σ := by
  have hw (w : Vec r) (i : Fin r) :
      (split w).coeff (r-(i.val+1)) = BinaryForms.elementary (-w) i := by
    have hh : split w = ∏ j, (Polynomial.X + C ((-w) j)) := by simp [split,sub_eq_add_neg]
    rw [hh,Finset.prod_X_add_C_coeff _ _ (by simp)]
    have he : r - (r - (i.val + 1)) = i.val + 1 := by omega
    simp [BinaryForms.elementary,MvPolynomial.esymm,map_sum,map_prod,he]
  have he : BinaryForms.elementary (-u) = BinaryForms.elementary (-v) := by
    ext i
    rw [← hw,h,hw]
  obtain ⟨σ,hσ⟩ := BinaryForms.perm_of_elementary he
  exact ⟨σ,funext fun i ↦ neg_injective (congrFun hσ i)⟩

end FiniteHilbert.LongScalar
