import FiniteHilbert.StableScalars

/-! Faithful action on a stable set generating a finite extension. -/
noncomputable section
namespace FiniteHilbert.Parameters

open IntermediateField Module
variable {k : Subfield ℂ} {x y : ℂ} {S T : Set ℂ} {σ : ℂ ≃+* ℂ}

variable {E : IntermediateField k ℂ}

def valueIn (hs : S ⊆ (E : Set ℂ)) (x : S) : E := ⟨x.val,hs x.property⟩

theorem StableScalars.aut_mem (h : StableScalars k S) [FiniteDimensional k E]
    (hs : S ⊆ (E : Set ℂ)) (g : E ≃ₐ[k] E) (x : S) :
    (g (valueIn hs x)).val ∈ S := by
  letI : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨σ,hσ,he⟩ := extend_embedding (E.val.comp g.toAlgHom)
  have e : σ x.val = (g (valueIn hs x)).val := he (valueIn hs x)
  rw [← e]
  exact h x.property hσ

def StableScalars.perm (h : StableScalars k S) (hf : S.Finite) [FiniteDimensional k E]
    (hs : S ⊆ (E : Set ℂ)) (g : E ≃ₐ[k] E) : Equiv.Perm S :=
  letI := hf.to_subtype
  let f : S → S := fun x ↦ ⟨_,h.aut_mem hs g x⟩
  have hi : Function.Injective f := by
    intro x y he
    have hxy : g (valueIn hs x) = g (valueIn hs y) := Subtype.ext
      (congrArg (fun z : S ↦ z.val) he)
    exact Subtype.ext (congrArg (fun z : E ↦ z.val) (g.injective hxy))
  Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

def StableScalars.action (h : StableScalars k S) (hf : S.Finite) [FiniteDimensional k E]
    (hs : S ⊆ (E : Set ℂ)) : (E ≃ₐ[k] E) →* Equiv.Perm S :=
  MonoidHom.mk' (M := E ≃ₐ[k] E) (G := Equiv.Perm S) (h.perm hf hs) (by
    intro f g
    apply Equiv.ext
    intro x
    rfl)

theorem StableScalars.faithful (h : StableScalars k S) (hf : S.Finite) [FiniteDimensional k E]
    (hs : S ⊆ (E : Set ℂ)) (he : adjoin k S = E) : Function.Injective (h.action hf hs) := by
  subst E
  intro f g e
  have eq : f.toAlgHom = g.toAlgHom := by
    apply adjoin_algHom_ext k
    intro z hz
    exact Subtype.ext (congrArg (fun a : Equiv.Perm S ↦ (a ⟨z,hz⟩).val) e)
  exact AlgEquiv.ext fun z ↦ DFunLike.congr_fun eq z

theorem StableScalars.full (h : StableScalars k S) (hf : S.Finite) [FiniteDimensional k E]
    (hs : S ⊆ (E : Set ℂ)) (he : adjoin k S = E)
    (hc : Nat.card (E ≃ₐ[k] E) = S.ncard.factorial) :
    Function.Bijective (h.action hf hs) := by
  classical
  letI := hf.fintype
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨h.faithful hf hs he,?_⟩
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_perm,← Nat.card_eq_fintype_card,
    Set.Nat.card_coe_set_eq]

end FiniteHilbert.Parameters
