import FiniteHilbert.ScalarExactSources
import FiniteHilbert.ScalarCommonDimension

/-!
# The exact outgoing labels of a long scalar source determine a constructible family
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical ENat
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e r l j : ℕ} {u v : Vec r} {J : Finset ℕ} {js p : List ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

def missing (n : ℕ) (J : Finset ℕ) := Finset.Icc 1 n \ J

theorem as_inter (J : Finset ℕ) (hv : Common.Labels n J) :
    family he J = Common.family he J ∩
      {x | ∀ j : ↥(missing n J), ¬ Arrow x (monoClass (lower n) he.le j.val)} := by
  ext x
  constructor
  · rintro ⟨u,hu,hj,rfl⟩
    refine ⟨⟨_,degree_le hv,u,hu,by rw [hj],rfl⟩,fun j h ↦ ?_⟩
    have hb := Finset.mem_sdiff.mp j.property
    have hi := (Finset.mem_Icc.mp hb.1).2
    have hc := mono_cover (lower n) he (show degree J ≤ n+2-2 by simpa using degree_le hv)
      (Common.two_iff.mp hu) (by simpa using hi)
    exact hb.2 ((Finset.ext_iff.mp hj j.val).mp (hc.mp h))
  rintro ⟨⟨r,hr,u,hu,hj,rfl⟩,h⟩
  apply mem_family he hu
  refine Finset.Subset.antisymm ?_ hj
  intro j hju
  have hw := exponent_bounds (positive (Common.two_iff.mp hu)) hju
  by_contra hn
  have hm : j ∈ missing n J := Finset.mem_sdiff.mpr
    ⟨Finset.mem_Icc.mpr ⟨hw.1,hw.2.trans hr⟩,hn⟩
  exact h ⟨j,hm⟩ ((mono_cover (lower n) he (by omega) (Common.two_iff.mp hu)
    (show j ≤ n+2-2 by omega)).mpr hju)

open Moduli

theorem constructible (hv : Common.Labels n J) : Moduli.Constructible (family he J) := by
  rw [as_inter he J hv]
  apply (Common.constructible he hv).inter
  apply Constructible.all (P := fun a (j : ↥(missing n J)) ↦
    ¬ Arrow a (monoClass (lower n) he.le j.val))
  intro j
  have h := (constructible_closed (H := hilbert (n+2) e) isClosed_univ).diff
    (constructible_sources (monoClass (lower n) he.le j.val))
  simpa [Set.diff_eq,Set.compl_setOf] using h

theorem stable (k : Subfield ℂ) (J : Finset ℕ) : FixedFamily k ∅ (family he J) := by
  rintro σ _ _ ⟨u,hu,hj,rfl⟩
  have h : SameBlocks u (σ ∘ u) := fun i j ↦ σ.injective.eq_iff.symm
  rw [twist_algebra]
  exact ⟨_,hu.trans_eq h.profile.1,(transport h.profile).symm.trans hj,rfl⟩

theorem spectrum (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) (hb : 2 ≤ best js) :
    (∃ x ∈ family he js.toFinset, count k x = l) ↔ l ≤ best js - 2 ∧ Available k l := by
  constructor
  · rintro ⟨_,⟨u,hu,hj,rfl⟩,rfl⟩
    have h := count_le_distinct (lower n) he k
      (show degree js.toFinset ≤ n+2-2 by simpa using degree_le hv) u
    rw [support_card] at h
    exact ⟨h.trans (Nat.sub_le_sub_right (upper hu hj) _),count_available _ _⟩
  rintro ⟨hl,ha⟩
  obtain ⟨u,hu,hj⟩ := maximal_support hb
  obtain ⟨v,hs,hc⟩ := affine_rank (lower n) he k
    (show degree js.toFinset ≤ n+2-2 by simpa using degree_le hv) u (by omega) ha
  exact ⟨_,mem_family he (hb.trans_eq (hu.symm.trans hs.profile.1))
    ((transport hs.profile).symm.trans hj),hc⟩

theorem dimension_iff (hv : Common.Labels n js.toFinset) (hb : 2 ≤ best js) (l : ℕ) :
    natDim l ≤ affineDim (code '' family he js.toFinset) ↔ l ≤ best js - 2 := by
  letI := prime_countable
  rw [(stable he ⊥ _).code_dimension (constructible he hv)]
  exact (spectrum he ⊥ hv hb).trans (and_iff_left (available_countable _ _))

theorem dimension (hv : Common.Labels n js.toFinset) (hb : 2 ≤ best js) :
    affineDim (code '' family he js.toFinset) = natDim (best js - 2) := by
  obtain ⟨a,ha⟩ := (nonempty he).mpr hb
  obtain ⟨l,hl⟩ := Fibers.affine_nat (S := code '' family he js.toFinset) ⟨_,a,ha,rfl⟩
  have h₁ := (dimension_iff he hv hb l).mp hl.ge
  have h₂ := natDim_le_natDim.mp (((dimension_iff he hv hb _).mpr le_rfl).trans_eq hl)
  exact hl.trans (congrArg natDim (le_antisymm h₁ h₂))

end FiniteHilbert.LongScalar.Exact
