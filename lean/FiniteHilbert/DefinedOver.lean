import FiniteHilbert.SparseEquation

/-!
# Boolean combinations of equations over a subfield

The closure of a stable set has finitely many defining equations
over the base. This statement requires no constructibility hypothesis.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {S T : Set (ι → ℂ)}

/-- A finite Boolean formula using polynomials with coefficients in k. -/
inductive DefinedOver (k : Subfield ℂ) : Set (ι → ℂ) → Prop
  | eqn (p : MvPolynomial ι k) : DefinedOver k {x | aeval x p = 0}
  | univ : DefinedOver k Set.univ
  | inter {U V} : DefinedOver k U → DefinedOver k V → DefinedOver k (U ∩ V)
  | union {U V} : DefinedOver k U → DefinedOver k V → DefinedOver k (U ∪ V)
  | compl {U} : DefinedOver k U → DefinedOver k Uᶜ

theorem DefinedOver.diff (h : DefinedOver k S) (g : DefinedOver k T) :
    DefinedOver k (S \ T) := h.inter g.compl

theorem eval_over (p : MvPolynomial ι k) (x : ι → ℂ) :
    eval x (map k.subtype p) = aeval x p := by
  rw [eval_map,aeval_def]
  rfl

theorem eval_over_twist {σ : ℂ ≃+* ℂ} (hσ : Fixes k ∅ σ)
    (p : MvPolynomial ι k) (x : ι → ℂ) : aeval (σ ∘ x) p = σ (aeval x p) := by
  have he : σ.toRingHom.comp k.subtype = k.subtype :=
    RingHom.ext fun z ↦ hσ.1 _ z.property
  rw [← eval_over,← eval_over]
  change _ = σ.toRingHom _
  rw [eval₂_comp,← eval_map,map_map,he]
  rfl

theorem DefinedOver.stable (h : DefinedOver k S) : Stable k ∅ S := by
  induction h with
  | eqn p =>
    intro σ hσ x hx
    exact (eval_over_twist hσ p x).trans ((congrArg σ hx).trans (map_zero σ))
  | univ => exact fun _ _ _ _ ↦ trivial
  | inter _ _ hu hv => exact fun σ hσ x hx ↦ ⟨hu σ hσ x hx.1,hv σ hσ x hx.2⟩
  | union _ _ hu hv => exact fun σ hσ x ↦ Or.imp (hu σ hσ x) (hv σ hσ x)
  | compl _ hu => exact fun _ hσ _ hx hy ↦ hx ((hu.iff hσ).mp hy)

theorem DefinedOver.constructible [Fintype ι] (h : DefinedOver k S) : ConstructibleSet S := by
  induction h with
  | eqn p => exact constructible_zero ⟨map k.subtype p,fun x ↦ (eval_over p x).symm⟩
  | univ => exact constructible_univ
  | inter _ _ hu hv => exact hu.inter hv
  | union _ _ hu hv => exact hu.union hv
  | compl _ hu => exact hu.compl

theorem DefinedOver.finset (s : Finset (MvPolynomial ι k)) :
    DefinedOver k {x : ι → ℂ | ∀ p ∈ s, aeval x p = 0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (DefinedOver.univ (k := k) (ι := ι))
  | @insert p s _ ih =>
    convert (DefinedOver.eqn p).inter ih using 1
    ext x
    simp

theorem Stable.finite_equations [Fintype ι] (h : Stable k ∅ S) :
    ∃ s : Finset (MvPolynomial ι k), zeroLocus (vanishingIdeal S) =
      {x : ι → ℂ | ∀ p ∈ s, aeval x p = 0} := by
  let I := Ideal.comap (map k.subtype) (vanishingIdeal S)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  have he : Ideal.span (s : Set (MvPolynomial ι k)) = I := hs
  refine ⟨s,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx p hp
    rw [← eval_over]
    apply hx
    exact Ideal.mem_comap.mp (show p ∈ I by rw [← he]; exact Ideal.subset_span hp)
  intro x hx
  have hk : I ≤ RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] ℂ) := by
    rw [← he,Ideal.span_le]
    exact fun _ hp ↦ RingHom.mem_ker.mpr (hx _ hp)
  by_contra hn
  obtain ⟨p,hp,hnp⟩ := h.separating_equation hn
  exact hnp ((eval_over p x).trans (RingHom.mem_ker.mp (hk (Ideal.mem_comap.mpr hp))))

theorem Stable.defined_closure [Fintype ι] (h : Stable k ∅ S) :
    DefinedOver k (zeroLocus (vanishingIdeal S)) := by
  obtain ⟨s,hs⟩ := h.finite_equations
  rw [hs]
  exact DefinedOver.finset s

end FiniteHilbert.Parameters
