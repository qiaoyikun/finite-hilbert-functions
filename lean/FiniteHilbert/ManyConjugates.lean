import FiniteHilbert.FiniteConjugates

/-!
# Continuum many conjugates inside a principal open
-/

noncomputable section
open HilbertModality MvPolynomial Cardinal
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {B : Set ℂ}
  {S : Set (ι → ℂ)} {x : ι → ℂ} {p : MvPolynomial ι ℂ}

theorem Stable.local_many (h : Stable k B S) (hx : x ∈ S)
    (hp : eval x p ≠ 0) {i : ι} (hi : x i ∉ fieldOf k B) :
    #ℂ ≤ #↥{y ∈ S | eval y p ≠ 0} := by
  let A := ↥{y ∈ S | eval y p ≠ 0}
  obtain ⟨T,⟨e⟩,ht⟩ := many_conjugates hi
  choose σ hσ he using fun z : ℂ ↦ ht (e z) (e z).property
  obtain ⟨t,hh⟩ := finite_someConjugate k B p
  have hu (z : ℂ) : (σ z) ∘ x ∈ someConjugate k B p := by
    refine ⟨_,(hσ z).symm,?_⟩
    rwa [show ⇑(σ z).symm ∘ ((σ z) ∘ x) = x from
      funext fun j ↦ (σ z).symm_apply_apply (x j)]
  choose τ hτ using fun z ↦ hh _ (hu z)
  let f (z : ℂ) : t × A :=
    ⟨τ z,_,h _ ((hσ z).trans (τ z).val.property) x hx,hτ z⟩
  have hf : Function.Injective f := by
    intro z w heq
    have hl : τ z = τ w := congrArg Prod.fst heq
    have hr : (τ z).val.val (σ z (x i)) = (τ w).val.val (σ w (x i)) :=
      congrArg (fun v ↦ v.2.val i) heq
    rw [hl,he,he] at hr
    exact e.injective (Subtype.ext ((τ w).val.val.injective hr))
  haveI : Infinite A := by
    by_contra hn
    letI := not_infinite_iff_finite.mp hn
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ) (Finite.of_injective f hf)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul_right' ((lt_aleph0_of_finite t).le.trans (aleph0_le_mk A)) _).trans_eq
    (Cardinal.mul_eq_self (aleph0_le_mk A))

end FiniteHilbert.Parameters
