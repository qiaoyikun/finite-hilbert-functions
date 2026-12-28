import FiniteHilbert.SplitProfile
import FiniteHilbert.ParameterCounts
import FiniteHilbert.FormBaseChange
import FiniteHilbert.IndependentSimple

/-! Count a set of algebraic vertices using a base-field parameter
with finite fibres. This applies to split forms and to unmarked
forms over the base, even when a divisor need not split there. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open Cardinal

def models (k : Subfield ℂ) (H : HF) : Set (Classes H) := {a | HasForm k a}

theorem models_algebraic (k : Subfield ℂ) (H : HF) :
    models k H ⊆ {a | count k a = 0} :=
  fun a ha ↦ (count_zero k a).mpr (HasForm.mono ha (base_le k ∅))

theorem card_of_parameters (f : k → Classes H) (hf : ∀ t, f t ∈ S)
    (h : ∀ a, (f ⁻¹' {a}).Finite) (hs : S ⊆ {a | count k a = 0}) :
    Nonempty (S ≃ k) := by
  let g : k → S := fun t ↦ ⟨f t,hf t⟩
  have hg (a : S) : (g ⁻¹' {a}).Finite :=
    (h a.val).subset fun _ ht ↦ congrArg Subtype.val (show g _ = a from ht)
  letI := infinite_of_finite_fibres hg
  letI := infinite_of_finite_fibres h
  have h₁ := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le (c := ℵ₀) g
    (fun a ↦ lift_le_aleph0.mpr (hg a).lt_aleph0.le)
  rw [lift_uzero,mk_mul_aleph0_eq] at h₁
  obtain ⟨e⟩ := zero_over k H
  apply lift_mk_eq'.mp
  rw [lift_uzero]
  apply le_antisymm _ h₁
  rw [← lift_mk_eq'.mpr ⟨e⟩,lift_uzero]
  exact mk_le_of_injective (Set.inclusion_injective hs)

theorem Diagram.profile_card (h : D.split k ⊆ S) (ha : S ⊆ {a | count k a = 0})
    (hs : 4 ≤ distinct u) : Nonempty (↥(S ∩ D.profileSet u) ≃ k) := by
  obtain ⟨f,hf,hg⟩ := D.motion k hs
  exact card_of_parameters f (fun t ↦ ⟨h (hf t).1,(hf t).2⟩) hg (fun _ hx ↦ ha hx.1)

theorem Diagram.diagram_card (h : D.split k ⊆ S) (ha : S ⊆ {a | count k a = 0})
    (hd : 4 ≤ d) : Nonempty (S ≃ k) := by
  let u : Vec d := fun i ↦ (i.val : ℂ)
  have hi : Function.Injective u := fun _ _ e ↦ Fin.ext (Nat.cast_injective (R := ℂ) e)
  have hs : 4 ≤ distinct u := by rwa [simple_support hi]
  obtain ⟨f,hf,hg⟩ := D.motion k hs
  exact card_of_parameters f (fun t ↦ h (hf t).1) hg ha

end FiniteHilbert.BinaryForms
