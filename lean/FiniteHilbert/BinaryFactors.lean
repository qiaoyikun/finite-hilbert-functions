import FiniteHilbert.BinaryPolynomial
import FiniteHilbert.RootMaps

/-!
# Ordered factorizations in the monic chart
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open Polynomial
variable {L : HF} {d : ℕ}

def affine (L : HF) (u : Vec (deg L)) : Form L :=
  Terminal.product (two L) (tip ∘ u)

theorem affine_monic (u : Vec (deg L)) : coefficient L (deg L) (affine L u) = 1 := by
  rw [highest,affine,sample_product]
  change (∏ i, SymSq.dual 2 (tip (u i)) ![1,0]) = 1
  simp [dot_two]

theorem affine_ne (u : Vec (deg L)) : affine L u ≠ 0 := by
  intro h
  have e := affine_monic (L := L) u
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem affine_perm (u : Vec (deg L)) (σ : Equiv.Perm (Fin (deg L))) :
    affine L (u ∘ σ) = affine L u :=
  product_perm (H := two L) (tip ∘ u) σ

theorem affine_polynomial (u : Vec (deg L)) :
    dehom L (affine L u) = ∏ i, (Polynomial.X + C (u i)) := by
  simp [affine,dehom_product]

theorem factor_monic {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = d) :
    ∃ u : Vec d, p = ∏ i, (Polynomial.X + C (u i)) := by
  have hs : p.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hcard : p.roots.toList.length = d := by
    simpa [hd] using (natDegree_eq_card_roots hs).symm
  obtain ⟨x,hx⟩ : ∃ x : Vec d, List.ofFn x = p.roots.toList := by
    rw [← hcard]
    exact ⟨_,List.ofFn_get _⟩
  refine ⟨-x,?_⟩
  conv_lhs => rw [eq_prod_roots_of_monic_of_splits_id hm hs,
    ← Multiset.coe_toList p.roots,← hx,Multiset.map_coe,Multiset.prod_coe,
    List.map_ofFn,List.prod_ofFn]
  simp [Function.comp_def,sub_eq_add_neg]

theorem factor (w : Form L) (he : coefficient L (deg L) w = 1) :
    ∃ u : Vec (deg L), w = affine L u := by
  change (dehom L w).coeff (deg L) = 1 at he
  obtain ⟨u,hu⟩ := factor_monic
    (monic_of_natDegree_le_of_coeff_eq_one _ (dehom_le w) he)
    (natDegree_eq_of_le_of_coeff_ne_zero (dehom_le w) (by rw [he]; exact one_ne_zero))
  exact ⟨u,dehom_injective L (hu.trans (affine_polynomial u).symm)⟩

end FiniteHilbert.BinaryForms
