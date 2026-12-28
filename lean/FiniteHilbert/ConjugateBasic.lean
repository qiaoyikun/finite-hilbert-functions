import FiniteHilbert.PointOrbits

/-!
# Polynomial nonvanishing up to a field conjugation

The union of the conjugates of a principal open is the complement
of the common zeros of the conjugate polynomials.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} (k : Subfield ℂ) (B : Set ℂ) (p : MvPolynomial ι ℂ)

def someConjugate :=
  {z : ι → ℂ | ∃ σ : ℂ ≃+* ℂ, Fixes k B σ ∧ eval (σ ∘ z) p ≠ 0}

theorem stable_someConjugate : Stable k B (someConjugate k B p) := by
  rintro σ hσ z ⟨τ,hτ,ht⟩
  refine ⟨σ.symm.trans τ,hσ.symm.trans hτ,?_⟩
  rwa [show ⇑(σ.symm.trans τ) ∘ (σ ∘ z) = τ ∘ z from
    funext fun i ↦ congrArg τ (σ.symm_apply_apply (z i))]

theorem eval_conjugate_zero (σ : ℂ ≃+* ℂ) (w : ι → ℂ) :
    eval w (map (σ.symm : ℂ →+* ℂ) p) = 0 ↔ eval (σ ∘ w) p = 0 := by
  have e := eval₂_comp (σ.symm : ℂ →+* ℂ) (σ ∘ w) p
  rw [show ⇑(σ.symm : ℂ →+* ℂ) ∘ (σ ∘ w) = w from
    funext fun i ↦ σ.symm_apply_apply (w i)] at e
  rw [eval_map,← e]
  exact map_eq_zero_iff σ.symm σ.symm.injective

theorem constructible_someConjugate : ConstructibleSet (someConjugate k B p) := by
  let F := {z : ι → ℂ | z ∉ someConjugate k B p}
  have he : someConjugate k B p = (zeroLocus (vanishingIdeal F))ᶜ := by
    ext z
    constructor
    · rintro ⟨σ,hσ,hn⟩ hz
      let q := map (σ.symm : ℂ →+* ℂ) p
      have test (w : ι → ℂ) : eval w q = 0 ↔ eval (σ ∘ w) p = 0 :=
        eval_conjugate_zero p σ w
      apply hn
      apply (test z).mp
      exact mem_zeroLocus_iff.mp hz q (mem_vanishingIdeal_iff.mpr fun w hw ↦
        (test w).mpr (by_contra fun h ↦ hw ⟨σ,hσ,h⟩))
    exact fun h ↦ by_contra fun hz ↦ h (zeroLocus_vanishingIdeal_le F hz)
  rw [he]
  exact (algebraic_zeroLocus _).constructible.compl

variable {k B} {S : Set (ι → ℂ)} [Fintype ι]

theorem Stable.open_rank (hs : Stable k B S) (hc : ConstructibleSet S) (hB : B.Finite)
    (hd : affineDim S ≤ affineDim {x ∈ S | eval x p ≠ 0}) (n : ℕ) :
    natDim n ≤ affineDim S ∧ Available k (trSize k B + n) ↔
      ∃ x ∈ S, eval x p ≠ 0 ∧ rankAt k B x = n := by
  let T := S ∩ someConjugate k B p
  have ht : Stable k B T := fun σ hσ x hx ↦
    ⟨hs σ hσ x hx.1,stable_someConjugate k B p σ hσ x hx.2⟩
  have he : affineDim S ≤ affineDim T := by
    apply hd.trans
    exact affineDim_mono fun x h ↦ ⟨h.1,_,Fixes.refl k B,h.2⟩
  constructor
  · rintro ⟨hn,ha⟩
    obtain ⟨x,⟨hx,σ,hσ,hp⟩,hr⟩ := (ht.truncated hB
      (hc.inter (constructible_someConjugate k B p)) n).mp ⟨hn.trans he,ha⟩
    have hfix : σ '' B = B := Set.image_congr (f := σ) (g := id)
      (fun z hz ↦ hσ.2 z hz) |>.trans (Set.image_id B)
    have hm := (hσ.mono (Set.empty_subset _)).rankAt_image B x
    rw [hfix] at hm
    exact ⟨_,hs σ hσ x hx,hp,hm.trans hr⟩
  rintro ⟨x,hx,_,hr⟩
  exact (hs.truncated hB hc n).mpr ⟨x,hx,hr⟩

end FiniteHilbert.Parameters
