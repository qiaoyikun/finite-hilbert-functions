import HilbertModality.Chevalley
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Cardinality of constructible subsets

Projection onto one coordinate reduces the lower bound for an infinite constructible set
to the finite/cofinite alternative on an affine line. No continuum hypothesis is used.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert

variable {ι : Type}

/-- Composing a polynomial with a polynomial curve gives a univariate polynomial. -/
theorem eval_curve (f : ℂ → ι → ℂ)
    (hf : ∀ i, ∃ p : Polynomial ℂ, ∀ t, f t i = p.eval t) (p : MvPolynomial ι ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, MvPolynomial.eval (f t) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u + v, fun t ↦ by rw [map_add, hu, hv, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hf i
    exact ⟨u * v, fun t ↦ by rw [map_mul, hu, MvPolynomial.eval_X, hv, Polynomial.eval_mul]⟩

/-- A constructible condition on a polynomial curve holds finitely or cofinitely often. -/
theorem curve_dichotomy [Fintype ι] {S : Set (ι → ℂ)} (h : ConstructibleSet S)
    (f : ℂ → ι → ℂ) (hf : ∀ i, ∃ p : Polynomial ℂ, ∀ t, f t i = p.eval t) :
    (f ⁻¹' S).Finite ∨ (f ⁻¹' S)ᶜ.Finite := by
  apply h.induction_on (P := fun A ↦ (f ⁻¹' A).Finite ∨ (f ⁻¹' A)ᶜ.Finite)
  · intro p
    obtain ⟨q, hq⟩ := eval_curve f hf p
    by_cases hz : q = 0
    · right
      simp [Set.preimage_setOf_eq, hq, hz]
    · left
      exact (Polynomial.finite_setOf_isRoot hz).subset fun t ht ↦ (hq t).symm.trans ht
  · simp
  · intro A B ha hb
    rw [Set.preimage_inter, Set.compl_inter]
    rcases ha with ha | ha
    · exact .inl (ha.subset Set.inter_subset_left)
    rcases hb with hb | hb
    · exact .inl (hb.subset Set.inter_subset_right)
    exact .inr (ha.union hb)
  · intro A B ha hb
    rw [Set.preimage_union, Set.compl_union]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact .inl (ha.union hb)
      exact .inr (hb.subset Set.inter_subset_right)
    exact .inr (ha.subset Set.inter_subset_left)
  · intro A ha
    rwa [Set.preimage_compl, compl_compl, or_comm]

theorem affine_card_le [Fintype ι] : #(ι → ℂ) ≤ #ℂ := by
  rw [mk_arrow, lift_id, lift_id, mk_fintype ι]
  exact power_nat_le (aleph0_le_mk ℂ)

/-- One coordinate projection has infinite image, even for reducible sets. -/
theorem infinite_projection [Fintype ι] {S : Set (ι → ℂ)} (hi : S.Infinite) :
    ∃ i, ((fun x ↦ x i) '' S).Infinite := by
  by_contra! h
  let B (i : ι) := (fun x ↦ x i) '' S
  haveI (i : ι) : Finite (B i) := (show (B i).Finite from not_not.mp (h i)).to_subtype
  let g : S → ((i : ι) → B i) := fun x i ↦ ⟨x.val i, x.val, x.property, rfl⟩
  exact hi (Set.finite_coe_iff.mp (Finite.of_injective g fun x y hxy ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hxy i))))

theorem constructible_card [Fintype ι] {S : Set (ι → ℂ)}
    (hc : ConstructibleSet S) (hi : S.Infinite) : #S = #ℂ := by
  refine le_antisymm ((mk_set_le S).trans affine_card_le) ?_
  obtain ⟨i, h⟩ := infinite_projection hi
  let f : (ι → ℂ) → Unit → ℂ := fun x _ ↦ x i
  let g : ℂ → Unit → ℂ := fun t _ ↦ t
  have hfg : g ⁻¹' (f '' S) = (fun x ↦ x i) '' S := by
    ext t
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, congrFun he ()⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hd := curve_dichotomy (hc.image (f := f) (fun _ ↦ PolyOn.coord id i)) g
    (fun _ ↦ ⟨Polynomial.X, fun _ ↦ Polynomial.eval_X.symm⟩)
  rw [hfg] at hd
  have he := mk_compl_of_infinite _ ((hd.resolve_left h).lt_aleph0.trans_le (aleph0_le_mk ℂ))
  rw [compl_compl] at he
  exact he.ge.trans (mk_image_le)

end FiniteHilbert
