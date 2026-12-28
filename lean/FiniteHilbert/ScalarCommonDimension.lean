import FiniteHilbert.ScalarCommonRank

/-! Constructibility and dimension of the full simultaneous
source family in class coordinates. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Marked BinaryForms.Common Projection
open Parameters Descent
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

open Moduli Presentation

theorem no_constraints :
    family he ∅ = Moduli.stratum (hilbert (n+2) e)
      (e-(n+2)+1+3+offset (hilbert (n+2) e)) := by
  ext a
  change a ∈ family he ∅ ↔ orbitDimension a = _
  rw [orbit_shift,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨r,hr,u,hs,_,rfl⟩
    exact dim_many _ he (by omega) (two_iff.mp hs)
  intro h
  rcases strata (lower n) he a with rfl | rfl | ⟨j,hj,hb,rfl⟩ | ⟨r,u,hr,hu,rfl⟩
  · rw [dim_zero _ he] at h
    omega
  · rw [dim_constant _ he] at h
    omega
  · rw [dim_mono _ he hj hb] at h
    omega
  exact ⟨r,by omega,u,two_iff.mpr hu,Finset.empty_subset _,rfl⟩

theorem constrained (hv : Labels n J) (hn : J.Nonempty) :
    family he J = {a | ∀ j : ↥J, Arrow a (monoClass (lower n) he.le j.val)} := by
  ext a
  rw [family_iff he hv hn]
  exact ⟨fun h j ↦ h _ j.property,fun h j hj ↦ h ⟨j,hj⟩⟩

theorem constructible (hv : Labels n J) : Moduli.Constructible (family he J) := by
  rcases J.eq_empty_or_nonempty with rfl | hn
  · rw [no_constraints]
    exact constructible_stratum _ _
  rw [constrained he hv hn]
  exact Constructible.all fun _ ↦ constructible_sources _

theorem stable (k : Subfield ℂ) (hv : Labels n J) : FixedFamily k ∅ (family he J) := by
  rcases J.eq_empty_or_nonempty with rfl | hn
  · rw [no_constraints]
    exact fixed_stratum k _ _
  rw [constrained he hv hn]
  exact fun σ hσ a ha j ↦ source_fixed (lower n) he k j.val σ hσ a (ha j)

theorem dimension_iff (hv : Labels n J) (hn : (candidates n J).Nonempty) (l : ℕ) :
    natDim l ≤ affineDim (code '' family he J) ↔ l ≤ maxRoots n J - 2 := by
  letI := prime_countable
  rw [(stable he ⊥ hv).code_dimension (constructible he hv)]
  exact (spectrum he ⊥ hv hn).trans (and_iff_left (available_countable _ _))

theorem dimension (hv : Labels n J) (hn : (candidates n J).Nonempty) :
    affineDim (code '' family he J) = natDim (maxRoots n J - 2) := by
  obtain ⟨a,ha⟩ := (family_nonempty he hv).mpr hn
  obtain ⟨l,hl⟩ := Fibers.affine_nat (S := code '' family he J) ⟨_,a,ha,rfl⟩
  have h₁ := (dimension_iff he hv hn l).mp hl.ge
  have h₂ := natDim_le_natDim.mp (((dimension_iff he hv hn _).mpr le_rfl).trans_eq hl)
  exact hl.trans (congrArg natDim (le_antisymm h₁ h₂))

end FiniteHilbert.LongScalar.Common
