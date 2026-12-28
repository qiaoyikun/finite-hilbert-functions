import FiniteHilbert.InfinitesimalOrbit
import FiniteHilbert.ImageRank
import FiniteHilbert.OrbitDimension

/-!
# The orbit dimension formula

This works for all complex bilinear laws. On a Hilbert locus the same
Leibniz equations also compute dimensions on the presentation side.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {d : ℕ} {H : HF}

namespace OrbitParam
open Tangent

theorem image_orbit (b : Law d) :
    lawCoordinates '' lawOrbit b =
      value (coefficients b) '' {x | MvPolynomial.eval x (multiplier d) ≠ 0} := by
  have he : lawCoordinates ∘ product b = value (coefficients b) :=
    funext fun x ↦ funext (coefficients_spec b x)
  rw [← he,Set.image_comp]
  apply congrArg (Set.image lawCoordinates)
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,h⟩ := onto b c hc
    exact ⟨x,by change MvPolynomial.eval x _ ≠ 0; rwa [← multiplier_spec],h⟩
  rintro ⟨x,hx,rfl⟩
  exact mem b x (by rw [multiplier_spec]; exact hx)

theorem multiplier_ne (d : ℕ) : multiplier d ≠ 0 := by
  obtain ⟨x,hx,_⟩ := onto (0 : Law d) _ (lawOrbit_refl _)
  exact fun h ↦ hx (by rw [multiplier_spec,h,map_zero])

end OrbitParam

open OrbitParam in
theorem orbit_rank (b : Law d) :
    lawDim (lawOrbit b) = natDim (finrank ℂ (LinearMap.range (leibniz b))) := by
  obtain ⟨x,hx,he⟩ := Tangent.image_rank (coefficients b) (multiplier d) (multiplier_ne d)
  rw [← multiplier_spec] at hx
  rw [lawDim,image_orbit,he,rate_rank b hx]

def derivationDim (b : Law d) : ℕ := finrank ℂ (lawDerivations b)

theorem tangent_dimensions (b : Law d) :
    finrank ℂ (LinearMap.range (leibniz b)) + derivationDim b = d^2 := by
  have he := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := OrbitParam.Endom d)
    (V₂ := Law d) (leibniz b)
  rw [finrank_linearMap,finrank_pi,Fintype.card_fin] at he
  exact he.trans (sq _).symm

theorem orbit_derivations (b : Law d) :
    lawDim (lawOrbit b) = natDim (d^2 - derivationDim b) := by
  rw [orbit_rank,← tangent_dimensions b,Nat.add_sub_cancel]

theorem law_rank_at (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    orbitDimension a = finrank ℂ (LinearMap.range (leibniz b)) := by
  apply natDim_injective
  rw [← orbitDimension_spec,← orbit_rank]
  exact congrArg lawDim (lawOrbit_eq h).symm

theorem class_dimensions (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    orbitDimension a + derivationDim b = (radicalDim H)^2 ∧
    Presentation.fiberDimension a + derivationDim b = embDim H * radicalDim H := by
  have hd := (congrArg (· + derivationDim b) (law_rank_at a b h)).trans (tangent_dimensions b)
  have := Presentation.shift a
  exact ⟨hd,by omega⟩

theorem law_dimensions (b : Locus H) :
    orbitDimension (ofLaw b) + derivationDim b.val = (radicalDim H)^2 ∧
    Presentation.fiberDimension (ofLaw b) + derivationDim b.val = embDim H * radicalDim H :=
  class_dimensions _ _ ((eq_ofLaw_iff (ofLaw b) b).mp rfl)

def derivations (a : Classes H) : ℕ := derivationDim (rep a).val

theorem derivations_eq (a : Classes H) (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    derivations a = derivationDim b :=
  Nat.add_left_cancel ((class_dimensions a _ (lawOrbit_refl _)).1.trans (class_dimensions a b h).1.symm)

theorem derivation_drop (a b : Classes H) :
    orbitDimension a - orbitDimension b = derivations b - derivations a := by
  have := (class_dimensions a _ (lawOrbit_refl _)).1
  have := (class_dimensions b _ (lawOrbit_refl _)).1
  unfold derivations
  omega

theorem derivations_strictAnti (H : HF) : StrictAnti (derivations (H := H)) := by
  intro a b h
  have := dimension_strictMono H h
  have := derivation_drop b a
  omega

end FiniteHilbert
