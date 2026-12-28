import FiniteHilbert.ScalarConjugates

/-! Partition a finite stable set into orbits and count using the degrees of its points. -/
noncomputable section
namespace FiniteHilbert.Parameters

open IntermediateField Module
variable {k : Subfield ℂ} {x y : ℂ} {S T : Set ℂ} {σ : ℂ ≃+* ℂ}

def StableScalars (k : Subfield ℂ) (S : Set ℂ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃σ⦄, Fixes k ∅ σ → σ x ∈ S

theorem StableScalars.subset (h : StableScalars k S) (hx : x ∈ S) :
    scalarOrbit k x ⊆ S := by
  rintro _ ⟨σ,hσ,rfl⟩
  exact h hx hσ

theorem StableScalars.diff (h : StableScalars k S) (x : ℂ) :
    StableScalars k (S \ scalarOrbit k x) := by
  intro y hy σ hσ
  refine ⟨h hy.1 hσ,?_⟩
  rintro ⟨τ,hτ,he⟩
  exact hy.2 ⟨_,hτ.trans hσ.symm,by
    change σ.symm (τ x) = y
    rw [he,σ.symm_apply_apply]⟩

theorem StableScalars.dvd {m : ℕ} (h : StableScalars k S) (hf : S.Finite)
    (hd : ∀ x ∈ S, m ∣ (scalarOrbit k x).ncard) : m ∣ S.ncard := by
  induction S using (measure (fun T : Set ℂ ↦ T.ncard)).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    have hs := h.subset hx
    have hc := Set.ncard_diff_add_ncard_of_subset hs hf
    have hp := (Set.ncard_pos (hf.subset hs)).mpr ⟨x,self_scalar _ _⟩
    have lt : (S \ scalarOrbit k x).ncard < S.ncard := by omega
    rw [← hc]
    exact dvd_add (ih _ lt (h.diff x) hf.diff (fun y hy ↦ hd y hy.1)) (hd x hx)

theorem StableScalars.degree_dvd {E : IntermediateField k ℂ}
    (h : StableScalars k S) (hf : S.Finite) (he : ∀ x ∈ S, adjoin k {x} = E) :
    finrank k E ∣ S.ncard := by
  apply h.dvd hf
  intro x hx
  rw [← (scalar_degree (hf.subset (h.subset hx))).2,he x hx]

end FiniteHilbert.Parameters
