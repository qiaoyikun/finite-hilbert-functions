import FiniteHilbert.SupportRank
import FiniteHilbert.AttachedWeights
import FiniteHilbert.LongScalarSourceBound

/-! Every multiplicity profile realizes all available ranks
through the expected bound. The mark may be chosen arbitrarily
since the rank is unchanged by a finite extension. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Marked Parameters
variable {H : HF} {D : Diagram H d} {k : Subfield ℂ} {n e : ℕ} (he : n+2 < e)

theorem chart_profile (D : Diagram H d) (hn : n+1 = d) (u : Vec d) :
    ∃ l, ∃ w : Vec l, l ≤ n ∧ Above D he (LongScalar.algebra (lower n) he.le w) (D.map u) ∧
      profileData u = paddedProfile d w := by
  have hn' : n < d := by omega
  obtain ⟨x,hx⟩ := Marked.surjective D he hn (D.map u)
  have hx' := (graph D he hn' x _).mp hx
  rcases LongScalar.normal (lower n) he x.val with h|⟨l,hw,w,h⟩
  · exact (x.property h).elim
  rw [h] at hx'
  obtain ⟨v,hv,hp⟩ := project_profile D he hn' (show l ≤ n by omega) w
  exact ⟨l,w,by omega,hx',(profileData_eq.mpr (D.profile (hx'.unique hv))).trans hp⟩

variable (hD : Equivariant D)
include hD

theorem count_support_le (k : Subfield ℂ) (hd : 0 < d) (u : Vec d) :
    count k (D.map u) ≤ distinct u - 3 := by
  let n := d - 1
  have hn : n+1 = d := by unfold n; omega
  have he' : n+2 < n+3 := by omega
  obtain ⟨l,w,hw,ha,hp⟩ := chart_profile he' D hn u
  have hs : distinct u = distinct w + 1 := congrArg Prod.fst hp
  rw [← count_mark k hD ha,hs]
  have h := LongScalar.count_le_distinct (lower n) he' k (by omega : l ≤ n+2-2) w
  rw [LongScalar.support_card] at h
  omega

theorem profile_rank (k : Subfield ℂ) (hs : 3 ≤ distinct u)
    (hr : r ≤ distinct u-3) (ha : Available k r) :
    ∃ v, SameProfile u v ∧ count k (D.map v) = r := by
  let n := d - 1
  have hn : n+1 = d := by unfold n; have := distinct_le u; omega
  have he' : n+2 < n+3 := by omega
  obtain ⟨l,w,hw,h,hp⟩ := chart_profile he' D hn u
  have h₁ : distinct u = distinct w + 1 := congrArg Prod.fst hp
  obtain ⟨w',hw',ht⟩ := affine_rank (lower n) he' k (by omega : l ≤ n+2-2) w (by omega) ha
  obtain ⟨v,hv,hq⟩ := project_profile D he' (by omega) hw w'
  refine ⟨v,profileData_eq.mp ?_,(count_mark k hD hv).symm.trans ht⟩
  rw [hp,hq,paddedProfile,paddedProfile,hw'.profile.1,hw'.profile.2]

end FiniteHilbert.BinaryForms
