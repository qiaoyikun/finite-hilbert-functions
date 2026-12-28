import FiniteHilbert.ConjugateDegree
import FiniteHilbert.InvariantFibers
import HilbertModality.Constructible

/-!
# Descending a separating polynomial

Among the polynomials separating a point from the Zariski closure
choose one of minimal support. No nonzero equation can have strictly
smaller support contained in it. Normalizing one term therefore
makes the equation invariant under all automorphisms over the base.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι → ℂ)} {x : ι → ℂ}

private theorem smaller_support {p q : MvPolynomial ι ℂ} {i : ι →₀ ℕ}
    (h : q.support ⊆ p.support) (hi : i ∈ p.support) (hq : q.coeff i = 0) :
    q.support.card < p.support.card :=
  Finset.card_lt_card ⟨h,fun he ↦ mem_support_iff.mp (he hi) hq⟩

private theorem cancel_support {p q : MvPolynomial ι ℂ}
    (h : q.support ⊆ p.support) (c : ℂ) : (p - C c * q).support ⊆ p.support := by
  intro i hi
  by_contra hn
  have hn' : i ∉ q.support := fun he ↦ hn (h he)
  rw [mem_support_iff,not_not] at hn hn'
  apply mem_support_iff.mp hi
  rw [coeff_sub,coeff_C_mul,hn,hn',mul_zero,sub_zero]

private theorem minimal_equation (hx : x ∉ zeroLocus (vanishingIdeal S)) :
    ∃ p ∈ vanishingIdeal S, eval x p ≠ 0 ∧
      ∀ q ∈ vanishingIdeal S, q.support ⊆ p.support →
        q.support.card < p.support.card → q = 0 := by
  classical
  rw [mem_zeroLocus_iff] at hx
  push_neg at hx
  let P (n : ℕ) := ∃ p ∈ vanishingIdeal S, eval x p ≠ 0 ∧ p.support.card = n
  have hn : ∃ n, P n := by
    obtain ⟨p,hp,he⟩ := hx
    exact ⟨_,p,hp,he,rfl⟩
  obtain ⟨p,hp,he,hm⟩ := Nat.find_spec hn
  have bound (r : MvPolynomial ι ℂ) (hr : r ∈ vanishingIdeal S) (ht : eval x r ≠ 0) :
      p.support.card ≤ r.support.card := hm.trans_le (Nat.find_min' hn ⟨r,hr,ht,rfl⟩)
  refine ⟨p,hp,he,?_⟩
  intro q hq hs hl
  have hzero : eval x q = 0 := by_contra fun ht ↦ hl.not_ge (bound q hq ht)
  by_contra hne
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  let c := p.coeff i / q.coeff i
  have hv : eval x (p - C c * q) ≠ 0 := by
    rw [map_sub,map_mul,hzero,mul_zero,sub_zero]
    exact he
  refine (bound _ ((vanishingIdeal S).sub_mem hp
    ((vanishingIdeal S).mul_mem_left (C c) hq)) hv).not_gt
    (smaller_support (cancel_support hs c) (hs hi) ?_)
  rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ (mem_support_iff.mp hi),sub_self]


theorem Stable.map_equation (h : Stable k ∅ S) {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ)
    {p : MvPolynomial ι ℂ} (hp : p ∈ vanishingIdeal S) :
    map σ.toRingHom p ∈ vanishingIdeal S := by
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  have he := mem_vanishingIdeal_iff.mp hp _ (h σ.symm hσ.symm y hy)
  have eq : σ.toRingHom ∘ (σ.symm ∘ y) = y := funext fun _ ↦ σ.apply_symm_apply _
  rw [eval_map,← eq,← eval₂_comp,he,map_zero]

theorem Stable.separating_equation (h : Stable k ∅ S) (hx : x ∉ zeroLocus (vanishingIdeal S)) :
    ∃ p : MvPolynomial ι k, map k.subtype p ∈ vanishingIdeal S ∧
      eval x (map k.subtype p) ≠ 0 := by
  classical
  obtain ⟨p,hp,he,hm⟩ := minimal_equation hx
  have hn : p ≠ 0 := by rintro rfl; exact he (map_zero _)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hn)
  let q := C (p.coeff i)⁻¹ * p
  have hq : q ∈ vanishingIdeal S := (vanishingIdeal S).mul_mem_left _ hp
  have hqe : eval x q ≠ 0 := by
    rw [show q = _ from rfl,map_mul,eval_C]
    exact mul_ne_zero (inv_ne_zero (mem_support_iff.mp hi)) he
  have hqi : q.coeff i = 1 := by
    dsimp only [q]
    rw [coeff_C_mul,inv_mul_cancel₀ (mem_support_iff.mp hi)]
  have hs : q.support ⊆ p.support := by
    intro j hj
    rw [mem_support_iff] at hj ⊢
    exact fun ht ↦ hj (by rw [show q = _ from rfl,coeff_C_mul,ht,mul_zero])
  have fixed (σ : ℂ ≃+* ℂ) (hσ : Fixes k ∅ σ) : q = map σ.toRingHom q := by
    have hd := (vanishingIdeal S).sub_mem hq (h.map_equation hσ hq)
    have hu := (support_sub ι q (map σ.toRingHom q)).trans
      (Finset.union_subset hs ((support_map_subset _ _).trans hs))
    apply sub_eq_zero.mp
    apply hm _ hd hu
    apply smaller_support hu hi
    rw [coeff_sub,coeff_map,hqi,map_one,sub_self]
  have hr : q ∈ Set.range (map k.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_coeffs_iff.mp hz
    refine ⟨⟨q.coeff j,fixed_iff_mem.mp fun σ hσ ↦ ?_⟩,rfl⟩
    exact (coeff_map σ.toRingHom q j).symm.trans (congrArg (coeff j) (fixed σ hσ).symm)
  obtain ⟨r,hr⟩ := hr
  exact ⟨r,hr.symm ▸ hq,by rwa [hr]⟩

end FiniteHilbert.Parameters
