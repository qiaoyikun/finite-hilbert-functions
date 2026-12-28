import FiniteHilbert.ScalarCommonCounts
import FiniteHilbert.SupportRank
import FiniteHilbert.LongScalarSpectrum

/-! Parameter ranks at each degree and in their union. In
particular a maximum can always be attained at one of the two
candidate degrees when an independent tuple is available. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Common
open scoped Classical ENat
open BinaryForms BinaryForms.Marked BinaryForms.Common Projection
open Parameters Descent
variable {n e r l s j : ℕ} {u v : Vec r} {J : Finset ℕ}
variable (he : n+2 < e) {k : Subfield ℂ} {x : Space n e}

theorem slice_spectrum (k : Subfield ℂ) (hv : Labels n J) (hr : r ≤ n) (hp : Possible r J) :
    (∃ x ∈ slice he r J, count k x = l) ↔ l ≤ limit r J - 2 ∧ Available k l := by
  constructor
  · rintro ⟨_,⟨u,hs,hj,rfl⟩,rfl⟩
    have h := count_le_distinct (lower n) he k (by omega : r ≤ n+2-2) u
    rw [support_card] at h
    exact ⟨h.trans (Nat.sub_le_sub_right (le_limit hs hj).2 _),count_available _ _⟩
  rintro ⟨hl,ha⟩
  obtain ⟨u,hs,hj,ht⟩ := (possible hv).mp hp
  obtain ⟨v,hv,h⟩ := affine_rank (lower n) he k (by omega : r ≤ n+2-2) u (by omega) ha
  exact ⟨_,⟨v,hs.trans_eq hv.profile.1,
    weights_iff.mp ((weights_iff.mpr hj).transport hv.profile),rfl⟩,h⟩

theorem spectrum (k : Subfield ℂ) (hv : Labels n J) (hn : (candidates n J).Nonempty) :
    (∃ x ∈ family he J, count k x = l) ↔ l ≤ maxRoots n J - 2 ∧ Available k l := by
  constructor
  · rintro ⟨x,⟨r,hr,hx⟩,h⟩
    have hp := (slice_nonempty he hv).mp ⟨_,hx⟩
    obtain ⟨hl,ha⟩ := (slice_spectrum he k hv hr hp).mp ⟨x,hx,h⟩
    exact ⟨hl.trans (Nat.sub_le_sub_right (max_bound hv hr hp) _),ha⟩
  intro h
  obtain ⟨r,hr,ht⟩ := maximal_degree hn
  rw [ht] at h
  obtain ⟨x,hx,h⟩ := (slice_spectrum he k hv (candidate_le hv hr)
    (mem_candidates.mp hr).2).mpr h
  exact ⟨x,⟨_,candidate_le hv hr,hx⟩,h⟩

end FiniteHilbert.LongScalar.Common
