import FiniteHilbert.RankReduction
import FiniteHilbert.LinearExtension

/-! Similarity from ranks, by induction on the image of a shift. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

variable [FiniteDimensional K U] [FiniteDimensional K V]

def Similar (T : End K U) (S : End K V) : Prop :=
  ∃ e : U ≃ₗ[K] V, ∀ x, e (T x) = S (e x)

theorem lift_similar (hd : finrank K U = finrank K V)
    (h : Similar (part T t) (part S t)) : Similar T S := by
  obtain ⟨e,he⟩ := h
  have hg (x : range (shift T t)) :
      (shift S t).rangeRestrict (e x) = e ((shift T t).rangeRestrict x) := by
    rw [← shifted_part,← shifted_part,shift_apply,shift_apply,map_sub,map_smul,he]
  obtain ⟨g,hg'⟩ := LinearLift.on_image hd e hg
  refine ⟨g,fun x ↦ ?_⟩
  have hx := hg' x
  rw [shift_apply,shift_apply,map_sub,map_smul] at hx
  exact sub_left_injective hx

theorem SameRanks.similar [IsAlgClosed K] (h : SameRanks T S) : Similar T S := by
  induction hd : finrank K U using Nat.strong_induction_on generalizing U V with
  | h n ih =>
    rcases subsingleton_or_nontrivial U with hn|hn
    · haveI : Subsingleton V := (finrank_zero_iff (R := K)).mp
        (h.dims.symm.trans (finrank_zero_iff.mpr hn))
      exact ⟨LinearEquiv.ofFinrankEq (R := K) (M := U) (M' := V) h.dims,fun _ ↦ Subsingleton.elim _ _⟩
    obtain ⟨t,ht⟩ := smaller_image T
    apply lift_similar (t := t) h.dims
    exact ih _ (ht.trans_eq hd) (h.smaller ht) rfl

end FiniteHilbert.Operator
