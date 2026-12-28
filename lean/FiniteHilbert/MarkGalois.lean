import FiniteHilbert.MarkPermutation
import Mathlib.GroupTheory.Coset.Card

/-! The joint Galois group divides the product bound for every form and
is the full product of the block symmetric groups for independent support. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {P : ℕ → Prop} {c : Fin (d+1)}

theorem permutation_card (u : Vec d) (t : ℕ) (P : ℕ → Prop) :
    Nat.card (∀ c, Equiv.Perm ↥(rootBlock u t P c)) =
      ∏ c, (rootBlock u t P c).card.factorial := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_coe]

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem markAut_card (t : ℕ) (P : ℕ → Prop) :
    Nat.card (markField L u t P ≃ₐ[L] markField L u t P) =
      Module.finrank L (markField L u t P) := by
  letI := markField_finite hL t P
  letI := markField_galois hL t P
  rw [Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank L (markField L u t P)

theorem markField_divides (t : ℕ) (P : ℕ → Prop) :
    Module.finrank L (markField L u t P) ∣ ∏ c, (rootBlock u t P c).card.factorial := by
  rw [← markAut_card hL,← permutation_card]
  exact Subgroup.card_dvd_of_injective _ (markAction_injective hL t P)

variable (ht : Separates u t) (hu : IndependentSupport k u) (hK : L ≤ coefficientField k u)
  (P : ℕ → Prop)

include ht hu hK

theorem markAction_bijective : Function.Bijective (markAction hL t P) := by
  have hc := (markAut_card hL t P).trans
    ((markField_degree hL P ht hu hK).trans (permutation_card u t P).symm)
  letI := markField_finite hL t P
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨markAction_injective hL t P,hc⟩

def markGalois :
    (markField L u t P ≃ₐ[L] markField L u t P) ≃* (∀ c, Equiv.Perm ↥(rootBlock u t P c)) :=
  MulEquiv.ofBijective (markAction hL t P) (markAction_bijective hL ht hu hK P)

theorem markGalois_apply (g : markField L u t P ≃ₐ[L] markField L u t P)
    (c) (z : ↥(rootBlock u t P c)) :
    (markGalois hL ht hu hK P g c z).val = (g (blockRoot L z)).val := rfl

end FiniteHilbert.Moments
