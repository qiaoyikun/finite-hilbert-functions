import FiniteHilbert.MonomialWeight
import HilbertModality.LawToIdeal
import Mathlib.Data.Finsupp.Multiset

/-!
# Evaluation of monomials on a minimal generating tuple

The companion's truncated projection supplies exactly h₁ generators.
We pass to ordinary polynomials to work with the monomial ideal itself.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial

variable {A : LocalModel} {H : HF} {n : ℕ}

def mon (w : Word n) : Poly n := MvPolynomial.monomial w.toFinsupp 1

@[simp] theorem mon_zero : mon (0 : Word n) = 1 := by
  simp [mon,MvPolynomial.monomial_zero']

@[simp] theorem mon_letter (i : Fin n) : mon {i} = MvPolynomial.X i := by
  rw [mon,Multiset.toFinsupp_singleton]
  rfl

theorem mon_add (u v : Word n) : mon (u+v) = mon u * mon v := by
  rw [mon,mon,mon,map_add,MvPolynomial.monomial_mul,one_mul]

theorem term (m : Fin n →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial m c = c • mon m.toMultiset := by
  rw [mon,Finsupp.toMultiset_toFinsupp,MvPolynomial.smul_monomial,smul_eq_mul,mul_one]

theorem scalar_zero {c : ℂ} (h : algebraMap ℂ A.carrier c ∈ maximal A) : c = 0 := by
  by_contra hn
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h))
    ((isUnit_iff_ne_zero.mpr hn).map _)

variable (g : Poly n →ₐ[ℂ] A.carrier)

theorem mem_power (hg : ∀ i, g (MvPolynomial.X i) ∈ maximal A) (w : Word n) :
    g (mon w) ∈ maximal A ^ w.card := by
  induction w using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | cons i w ih =>
    rw [Multiset.card_cons,← Multiset.singleton_add,mon_add,mon_letter,map_mul,pow_succ']
    exact Ideal.mul_mem_mul (hg i) ih

theorem positive_span (hg : Function.Surjective g)
    (h : ∀ i, g (MvPolynomial.X i) ∈ maximal A) :
    powerSpace A 1 ≤ Submodule.span ℂ ((g ∘ mon) '' {w | w ≠ 0}) := by
  let U := Submodule.span ℂ ((g ∘ mon) '' {w | w ≠ 0})
  have hm : U ≤ powerSpace A 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Ideal.pow_le_pow_right (Multiset.card_pos.mpr hw) (mem_power g h w)
  have hall (p : Poly n) : ∃ c : ℂ, g p - algebraMap ℂ A.carrier c ∈ U := by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [term,map_smul]
      by_cases hz : m.toMultiset = 0
      · refine ⟨c,?_⟩
        rw [hz,mon_zero,map_one,Algebra.smul_def,mul_one,sub_self]
        exact zero_mem _
      refine ⟨0,?_⟩
      rw [map_zero,sub_zero]
      exact U.smul_mem c (Submodule.subset_span ⟨_,hz,rfl⟩)
    | add p q hp hq =>
      obtain ⟨c,hc⟩ := hp
      obtain ⟨d,hd⟩ := hq
      exact ⟨c+d,by rw [map_add,map_add,add_sub_add_comm]; exact add_mem hc hd⟩
  intro x hx
  obtain ⟨p,rfl⟩ := hg x
  obtain ⟨c,hc⟩ := hall p
  have he := sub_mem hx (hm hc)
  rw [sub_sub_cancel,powerSpace,pow_one] at he
  rw [scalar_zero (A := A) he,map_zero,sub_zero] at hc
  exact hc

theorem presentation (ha : HasHilbert A H) :
    ∃ g : Poly (embDim H) →ₐ[ℂ] A.carrier,
      Function.Surjective g ∧ ∀ i, g (MvPolynomial.X i) ∈ maximal A := by
  obtain ⟨f,hf,_,he⟩ := ha.exists_trunc_projection
  refine ⟨f.comp (Ideal.Quotient.mkₐ ℂ (cutoff H)),
    hf.comp (Ideal.Quotient.mkₐ_surjective ℂ (cutoff H)),fun i ↦ ?_⟩
  rw [← he]
  exact Ideal.mem_map_of_mem _ (truncVar_mem H i)

end FiniteHilbert.Monomial
