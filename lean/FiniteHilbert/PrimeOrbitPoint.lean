import FiniteHilbert.StableScalars

/-! Points of a finite stable set in a prime degree extension. -/
noncomputable section
namespace FiniteHilbert.Parameters

open IntermediateField Module
variable {k : Subfield ℂ} {x y : ℂ} {S T : Set ℂ} {σ : ℂ ≃+* ℂ}

variable {E : IntermediateField k ℂ}

theorem StableScalars.orbit_dvd (h : StableScalars k S) (hf : S.Finite)
    (hx : x ∈ S) (he : x ∈ E) : (scalarOrbit k x).ncard ∣ finrank k E := by
  rw [← (scalar_degree (hf.subset (h.subset hx))).2]
  exact finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr he)

theorem StableScalars.prime_point (h : StableScalars k S) (hf : S.Finite)
    (hs : S ⊆ (E : Set ℂ)) (hp : Nat.Prime (finrank k E)) (hn : ¬ finrank k E ∣ S.ncard) :
    ∃ x ∈ S, x ∈ k := by
  by_contra! he
  apply hn
  apply h.dvd hf
  intro x hx
  have hd := (Nat.dvd_prime hp).mp (h.orbit_dvd hf hx (hs hx))
  exact dvd_of_eq (hd.resolve_left (mt scalar_one.mp (he x hx))).symm

theorem base_mem (E : IntermediateField k ℂ) (h : x ∈ k) : x ∈ E :=
  E.algebraMap_mem (⟨x,h⟩ : k)

theorem degree_one_mem (he : x ∈ E) (h : finrank k E = 1) : x ∈ k := by
  have hd := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr he)
  rw [h,Nat.dvd_one,finrank_adjoin_simple_eq_one_iff,mem_bot] at hd
  obtain ⟨y,rfl⟩ := hd
  exact y.property

end FiniteHilbert.Parameters
