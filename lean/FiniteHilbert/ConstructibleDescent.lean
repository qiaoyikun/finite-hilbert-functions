import FiniteHilbert.RelativeOpen
import FiniteHilbert.DefinedOver

/-!
# Descent of constructible sets to the fixed field

Remove a constructible set from its closure. The new set remains
stable, and its vanishing ideal is strictly larger unless the old
set was empty. Hilbert's basis theorem terminates this process.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {S : Set (ι → ℂ)}

theorem Stable.defined (h : Stable k ∅ S) (hs : ConstructibleSet S) : DefinedOver k S := by
  suffices ∀ I : Ideal (MvPolynomial ι ℂ), ∀ T : Set (ι → ℂ),
      vanishingIdeal T = I → Stable k ∅ T → ConstructibleSet T → DefinedOver k T from
    this _ _ rfl h hs
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    rintro T rfl ht tc
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simpa only [Set.compl_univ] using (DefinedOver.univ (k := k) (ι := ι)).compl
    have hc := ht.defined_closure
    have hd : Stable k ∅ (zeroLocus (vanishingIdeal T) \ T) :=
      fun σ hσ x hx ↦ ⟨hc.stable σ hσ x hx.1,fun hy ↦ hx.2 ((ht.iff hσ).mp hy)⟩
    have hb := ih _ (strict_boundary tc hne) _ rfl hd (hc.constructible.diff tc)
    simpa only [Set.diff_diff_cancel_left (zeroLocus_vanishingIdeal_le T)] using hc.diff hb

theorem definedOver_iff : DefinedOver k S ↔ ConstructibleSet S ∧ Stable k ∅ S :=
  ⟨fun h ↦ ⟨h.constructible,h.stable⟩,fun h ↦ h.2.defined h.1⟩

end FiniteHilbert.Parameters
