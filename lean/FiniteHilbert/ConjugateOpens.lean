import FiniteHilbert.TwistTopology
import FiniteHilbert.ClassCode
import FiniteHilbert.PointOrbits
import FiniteHilbert.Noetherian

/-!
# Conjugates of an open set of classes

Saturating an open set under field automorphisms fixing k gives
a k-invariant open. Finitely many translates suffice.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli TopologicalSpace
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ) (U : Set (Classes H))

abbrev OverBase (k : Subfield ℂ) := {σ : ℂ ≃+* ℂ // Fixes k ∅ σ}

def conjugatesOpen : Set (Classes H) :=
  ⋃ σ : OverBase k, twistOrder σ.val H ⁻¹' U

theorem subset_conjugatesOpen : U ⊆ conjugatesOpen k U := by
  intro a ha
  refine Set.mem_iUnion.mpr ⟨⟨RingEquiv.refl ℂ,Fixes.refl k ∅⟩,?_⟩
  have he : twistOrder (RingEquiv.refl ℂ) H a = a := code_injective (code_twist _ _)
  exact Set.mem_preimage.mpr (he.symm ▸ ha)

theorem fixed_conjugatesOpen : FixedFamily k ∅ (conjugatesOpen k U) := by
  intro σ hσ a ha
  obtain ⟨τ,ht⟩ := Set.mem_iUnion.mp ha
  let ρ : OverBase k := ⟨_,hσ.symm.trans τ.property⟩
  refine Set.mem_iUnion.mpr ⟨ρ,?_⟩
  have he : twistOrder ρ.val H (twistOrder σ H a) = twistOrder τ.val H a := by
    apply code_injective
    rw [code_twist,code_twist,code_twist]
    exact funext fun i ↦ congrArg τ.val (σ.symm_apply_apply (code a i))
  rwa [Set.mem_preimage,he]

variable {U}

theorem isOpen_conjugatesOpen (hu : IsOpen U) : IsOpen (conjugatesOpen k U) :=
  isOpen_iUnion fun σ ↦ hu.preimage (continuous_twistOrder σ.val H)

theorem finite_conjugatesOpen (hu : IsOpen U) :
    ∃ t : Finset (OverBase k), ∀ a ∈ conjugatesOpen k U,
      ∃ σ : t, twistOrder σ.val.val H a ∈ U := by
  obtain ⟨t,ht⟩ := (NoetherianSpace.isCompact (conjugatesOpen k U)).elim_finite_subcover
    (fun σ : OverBase k ↦ twistOrder σ.val H ⁻¹' U)
    (fun σ ↦ hu.preimage (continuous_twistOrder _ _)) Set.Subset.rfl
  refine ⟨t,fun a ha ↦ ?_⟩
  obtain ⟨σ,hσ,he⟩ := Set.mem_iUnion₂.mp (ht ha)
  exact ⟨⟨σ,hσ⟩,he⟩

open Cardinal

private theorem finite_factor {X Y : Type 1} {I : Type} [Finite I] [Infinite X]
    (f : X → I × Y) (hf : Function.Injective f) : #X ≤ #Y := by
  haveI : Infinite Y := by
    by_contra h
    letI := not_infinite_iff_finite.mp h
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite X) (Finite.of_injective f hf)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_prod,lift_uzero]
  exact (mul_le_mul_right'
    ((lift_lt_aleph0.mpr (lt_aleph0_of_finite I)).le.trans (aleph0_le_mk Y)) _).trans_eq
    (mul_eq_self (aleph0_le_mk Y))

theorem conjugates_card {S : Set (Classes H)} (hs : FixedFamily k ∅ S) (hu : IsOpen U)
    {Y : Type*} [Infinite Y] (h : Nonempty (↥(conjugatesOpen k U ∩ S) ≃ Y)) :
    Nonempty (↥(U ∩ S) ≃ Y) := by
  obtain ⟨e⟩ := h
  let X := ↥(conjugatesOpen k U ∩ S)
  letI : Infinite X := Infinite.of_injective e.symm e.symm.injective
  obtain ⟨t,ht⟩ := finite_conjugatesOpen k hu
  choose σ hσ using fun x : X ↦ ht x.val x.property.1
  let f : X → t × ↥(U ∩ S) := fun x ↦
    ⟨σ x,_,hσ x,hs _ (σ x).val.property _ x.property.2⟩
  have hf : Function.Injective f := by
    intro x y he
    have hl : σ x = σ y := congrArg Prod.fst he
    have hr : twistOrder (σ x).val.val H x.val = twistOrder (σ y).val.val H y.val :=
      congrArg (fun p ↦ p.2.val) he
    rw [hl] at hr
    exact Subtype.ext ((twistOrder _ _).injective hr)
  have he : #↥(U ∩ S) = #X := le_antisymm
    (mk_le_mk_of_subset (Set.inter_subset_inter (subset_conjugatesOpen k U) Set.Subset.rfl))
    (finite_factor f hf)
  exact (Cardinal.eq.mp he).map (·.trans e)

end FiniteHilbert.Parameters
