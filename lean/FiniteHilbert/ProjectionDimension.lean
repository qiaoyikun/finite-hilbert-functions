import FiniteHilbert.FiniteProjection
import FiniteHilbert.ConstructibleMap
import FiniteHilbert.AffineSizes
import HilbertModality.FiniteTransport

/-!
# The optimal number of coordinates with finite fibres

For a constructible map with finite fibres on a constructible set
the image has the same dimension. The fibre cardinalities have a
common finite bound.
-/

noncomputable section
open HilbertModality HilbertModality.Fibers
namespace FiniteHilbert.Projection

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set (ι → ℂ)}
  {f : (ι → ℂ) → κ → ℂ} {m : ℕ}

theorem values_graph (P : κ → ι → ℚ) : ConstructibleMap (values P) :=
  Uniform.pull (Uniform.diagonal κ) (fun z : ι ⊕ κ → ℂ ↦ values P (z ∘ Sum.inl))
    (fun z ↦ z ∘ Sum.inr)
    (fun i ↦ PolyOn.sum (fun j ↦
      (PolyOn.const id (P i j : ℂ)).mul (PolyOn.coord id (Sum.inl j : ι ⊕ κ))))
    (fun i ↦ PolyOn.coord id (Sum.inr i : ι ⊕ κ))

omit [Fintype ι] [Fintype κ] in
private theorem reverse_eq (f : (ι → ℂ) → κ → ℂ) (S : Set (ι → ℂ)) (y : κ → ℂ) :
    reverse (fun x ↦ {f x}) S y = {x ∈ S | f x = y} := by
  ext x
  exact and_congr_right fun _ ↦ eq_comm

theorem FiniteFibres.uniform (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) :
    ∃ N : ℕ, ∀ y, {x ∈ S | f x = y}.ncard ≤ N := by
  have hr := reverse_def hf hs
  obtain ⟨N,hN⟩ := Uniform.finite_bound hr (fun y ↦ by rw [reverse_eq]; exact h y)
  exact ⟨N,fun y ↦ by rw [← reverse_eq]; exact hN y⟩

theorem FiniteFibres.dim (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) :
    affineDim (f '' S) = affineDim S := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp only [Set.image_empty,affineDim_empty]
  have h₁ := (decomposition _ hf).dimension hn (n := 0) (fun x _ ↦ affineDim_singleton (f x))
  have h₂ : ∀ y ∈ f '' S, affineDim (reverse (fun x ↦ {f x}) S y) = natDim 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [reverse_eq]
    refine le_antisymm (affineDim_le_zero_of_finite (h _)) ?_
    rw [← affineDim_singleton x]
    exact affineDim_mono (Set.singleton_subset_iff.mpr ⟨hx,rfl⟩)
  have h₃ := (decomposition _ (reverse_def hf hs)).dimension (hn.image f) h₂
  have he : ∀ x ∈ S, ({f x} : Set (κ → ℂ)) ⊆ f '' S :=
    fun x hx ↦ Set.singleton_subset_iff.mpr ⟨x,hx,rfl⟩
  have h₄ := h₃.symm.trans ((reverse_dim he).symm.trans h₁)
  change affineDim (f '' S) + 0 = affineDim S + 0 at h₄
  simpa using h₄

theorem FiniteFibres.dim_le (h : FiniteFibres f S) (hf : ConstructibleMap f)
    (hs : ConstructibleSet S) : affineDim S ≤ natDim (Fintype.card κ) := by
  rw [← h.dim hf hs,← Extra.univ_dim]
  exact affineDim_mono (Set.subset_univ _)

theorem finite_projection_iff (hs : ConstructibleSet S) (m : ℕ) :
    affineDim S ≤ natDim m ↔ ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S := by
  constructor
  · intro hd
    exact finite_projection hs fun h ↦ Nat.not_succ_le_self m (natDim_le_natDim.mp (h.trans hd))
  rintro ⟨P,hP⟩
  simpa only [Fintype.card_fin] using hP.dim_le (values_graph P) hs

theorem bounded_projection_iff (hs : ConstructibleSet S) (m : ℕ) :
    affineDim S ≤ natDim m ↔ ∃ (P : Fin m → ι → ℚ) (N : ℕ), ∀ y,
      {x ∈ S | values P x = y}.Finite ∧ {x ∈ S | values P x = y}.ncard ≤ N := by
  rw [finite_projection_iff hs]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨N,hN⟩ := hP.uniform (values_graph P) hs
    exact ⟨P,N,fun y ↦ ⟨hP y,hN y⟩⟩
  rintro ⟨P,_,hP⟩
  exact ⟨P,fun y ↦ (hP y).1⟩

end FiniteHilbert.Projection
