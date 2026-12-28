import FiniteHilbert.CountableForms

/-! Extension of finite free forms along a compatible map of coefficient
rings. For a field only its image in the complex numbers matters. -/
open HilbertModality TensorProduct
namespace FiniteHilbert.Descent

variable {H : HF} {a : Classes H}

theorem HasForm.changeBase {K F : Type} [CommRing K] [CommRing F]
    [Algebra K ℂ] [Algebra F ℂ] (h : HasForm K a) (f : K →+* F)
    (hf : ∀ x, algebraMap F ℂ (f x) = algebraMap K ℂ x) : HasForm F a := by
  letI : Algebra K F := f.toAlgebra
  letI : IsScalarTower K F ℂ := IsScalarTower.of_algebraMap_eq (fun x ↦ (hf x).symm)
  obtain ⟨R,_,_,n,⟨B⟩,⟨e⟩⟩ := h
  exact ⟨F ⊗[K] R,inferInstance,inferInstance,n,⟨B.baseChange F⟩,
    ⟨(Algebra.TensorProduct.cancelBaseChange K F ℂ ℂ R).trans e⟩⟩

theorem HasForm.mono {k L : Subfield ℂ} (h : HasForm k a) (hL : k ≤ L) :
    HasForm L a :=
  h.changeBase (Subfield.inclusion hL) (fun _ ↦ rfl)

theorem fieldRange_iff (K : Type) [Field K] [Algebra K ℂ] :
    HasForm K a ↔ HasForm (algebraMap K ℂ).fieldRange a := by
  let f := algebraMap K ℂ
  let g : K →+* f.fieldRange := f.codRestrict f.fieldRange fun x ↦ ⟨x,rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨g.injective,?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := RingEquiv.ofBijective g hg
  refine ⟨fun h ↦ h.changeBase g (fun _ ↦ rfl),fun h ↦ h.changeBase e.symm.toRingHom ?_⟩
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply x)

end FiniteHilbert.Descent
