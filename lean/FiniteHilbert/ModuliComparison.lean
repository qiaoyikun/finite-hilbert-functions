import FiniteHilbert.ClassConjugates
import FiniteHilbert.CompareByFields

/-!
# Fields of moduli under equivariant comparisons

For a correspondence with a finite fibre, the compositum of the two
fields has degree at most the size of the fibre over the field of the
fixed vertex. Both fields can be recovered inside ℂ.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H G : HF} {k : Subfield ℂ} {a : Classes H} {b : Classes G}
  {R : Classes H → Classes G → Prop}

theorem finite_fibre_degree {S : Set (Classes H)} (hs : S.Finite)
    (h : ∀ σ, Fixes k ∅ σ → twistOrder σ G b = b → twistOrder σ H a ∈ S) :
    let M := moduliField k b
    let E := moduliExtension M a
    E.toSubfield = M ⊔ moduliField k a ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ S.ncard := by
  have he : classOrbit (moduliField k b) a ⊆ S := by
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨h1,h2⟩ := fixes_moduliField.mp hσ
    exact h σ h1 h2
  obtain ⟨hf,hd⟩ := classOrbit_degree (hs.subset he)
  exact ⟨moduliField_base (base_le_moduliField k b) a,hf,
    hd.trans_le (Set.ncard_le_ncard he hs)⟩

theorem InvariantRelation.degree (h : InvariantRelation k R)
    (hf : {x | R x b}.Finite) (hab : R a b) :
    let M := moduliField k b
    let E := moduliExtension M a
    E.toSubfield = M ⊔ moduliField k a ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ {x | R x b}.ncard := by
  apply finite_fibre_degree hf
  intro σ hσ hb
  have hr := h σ hσ a b hab
  rwa [hb] at hr


theorem degree_of_equivariant {f : Classes H → Classes G}
    (h : ∀ σ, Fixes k ∅ σ → ∀ x, f (twistOrder σ H x) = twistOrder σ G (f x))
    (hf : {x | f x = f a}.Finite) :
    let M := moduliField k (f a)
    let E := moduliExtension M a
    E.toSubfield = moduliField k a ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ {x | f x = f a}.ncard := by
  have he := finite_fibre_degree (a := a) (b := f a) (k := k) hf
    (fun σ hσ ha ↦ (h σ hσ a).trans ha)
  exact ⟨he.1.trans (sup_eq_right.mpr (moduliField_of_equivariant h a)),he.2⟩

variable {c : Classes H}

theorem target_degree (k : Subfield ℂ) (h : Arrow a c) [Finite (Targets a)] :
    let M := moduliField k a
    let E := moduliExtension M c
    E.toSubfield = M ⊔ moduliField k c ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ {x | Arrow a x}.ncard := by
  apply finite_fibre_degree (Set.finite_coe_iff.mp (inferInstance : Finite (Targets a)))
  intro σ _ ha
  have he := (twist_arrow σ a c).mpr h
  rwa [ha] at he

theorem source_degree (k : Subfield ℂ) (h : Arrow a c) [Finite (Sources c)] :
    let M := moduliField k c
    let E := moduliExtension M a
    E.toSubfield = M ⊔ moduliField k a ∧ FiniteDimensional M E ∧
      Module.finrank M E ≤ {x | Arrow x c}.ncard := by
  apply finite_fibre_degree (Set.finite_coe_iff.mp (inferInstance : Finite (Sources c)))
  intro σ _ hc
  have he := (twist_arrow σ a c).mpr h
  rwa [hc] at he

end FiniteHilbert.Parameters
