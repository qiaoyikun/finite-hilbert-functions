import FiniteHilbert.CotangentTail
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! The actual symmetric multilinear product of cotangent vectors. -/

noncomputable section
open IsLocalRing Function
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {x : R} {d i : ℕ}

private def representative (u : CotangentSpace R) : maximalIdeal R :=
  surjInv (maximalIdeal R).toCotangent_surjective u

private theorem representative_spec (u : CotangentSpace R) :
    (maximalIdeal R).toCotangent (representative u) = u :=
  surjInv_eq (maximalIdeal R).toCotangent_surjective u

private def value (u : Fin i → CotangentSpace R) : Piece R i :=
  symbol R i (product (representative ∘ u))

theorem symbol_product_congr {f g : Fin i → maximalIdeal R}
    (he : ∀ j, (maximalIdeal R).toCotangent (f j) = (maximalIdeal R).toCotangent (g j)) :
    symbol R i (product f) = symbol R i (product g) := by
  have ha := ScalarTail.product_difference Finset.univ (fun j ↦ (f j).property)
    (fun j ↦ (g j).property) (fun j ↦ (maximalIdeal R).toCotangent_eq.mp (he j))
  rw [Finset.card_univ,Fintype.card_fin,← pow_add] at ha
  exact symbol_eq.mpr (Ideal.pow_le_pow_right (show i+1 ≤ 2+(i-1) by omega) ha)

private theorem value_rep (f : Fin i → maximalIdeal R) :
    value ((maximalIdeal R).toCotangent ∘ f) = symbol R i (product f) :=
  symbol_product_congr (fun _ ↦ representative_spec _)

private theorem value_update [DecidableEq (Fin i)] (u : Fin i → CotangentSpace R)
    (j : Fin i) (a : maximalIdeal R) :
    value (update u j ((maximalIdeal R).toCotangent a)) =
    symbol R i (product (update (representative ∘ u) j a)) := by
  have hh : (maximalIdeal R).toCotangent ∘ (representative ∘ u) = u :=
    funext fun _ ↦ representative_spec _
  rw [← value_rep,comp_update,hh]

private theorem product_update [DecidableEq (Fin i)] (f : Fin i → maximalIdeal R)
    (j : Fin i) (a : maximalIdeal R) :
    (product (update f j a)).val =
      a.val * ∏ k ∈ Finset.univ \ {j}, (f k).val := by
  change ∏ k, (Subtype.val ∘ update f j a) k = _
  rw [comp_update,Finset.prod_update_of_mem (Finset.mem_univ j)]
  rfl

/-- Multiplication in the associated graded ring, evaluated on its degree-one piece. -/
def multiplication (R : Type*) [CommRing R] [IsLocalRing R] (i : ℕ) :
    MultilinearMap (ResidueField R) (fun _ : Fin i ↦ CotangentSpace R) (Piece R i) where
  toFun := value
  map_update_add' u j a b := by
    obtain ⟨a,rfl⟩ := (maximalIdeal R).toCotangent_surjective a
    obtain ⟨b,rfl⟩ := (maximalIdeal R).toCotangent_surjective b
    rw [← map_add,value_update,value_update,value_update,← map_add]
    apply congrArg (symbol R i)
    apply Subtype.ext
    rw [Submodule.coe_add,product_update,product_update,product_update,Submodule.coe_add,add_mul]
  map_update_smul' u j c a := by
    obtain ⟨a,rfl⟩ := (maximalIdeal R).toCotangent_surjective a
    obtain ⟨c,rfl⟩ := residue_surjective c
    rw [show residue R c • (maximalIdeal R).toCotangent a =
      (maximalIdeal R).toCotangent (c • a) from
      (IsScalarTower.algebraMap_smul (ResidueField R) c _).trans (map_smul _ c a).symm,
      value_update,value_update,symbol_smul]
    apply congrArg (symbol R i)
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower,product_update,product_update,Submodule.coe_smul_of_tower,
      smul_eq_mul,smul_eq_mul,mul_assoc]

theorem multiplication_apply (f : Fin i → maximalIdeal R) :
    multiplication R i ((maximalIdeal R).toCotangent ∘ f) = symbol R i (product f) :=
  value_rep f

theorem multiplication_symmetric (u : Fin i → CotangentSpace R) (σ : Equiv.Perm (Fin i)) :
    multiplication R i (u ∘ σ) = multiplication R i u := by
  apply congrArg (symbol R i)
  apply Subtype.ext
  exact Equiv.prod_comp σ (fun j ↦ (representative (u j)).val)

/-- The pure symmetric tensor with the given scalar functional and value vector. -/
def pureTensor (L : CotangentSpace R →ₗ[ResidueField R] ResidueField R) (w : Piece R i) :
    MultilinearMap (ResidueField R) (fun _ : Fin i ↦ CotangentSpace R) (Piece R i) :=
  ((MultilinearMap.mkPiAlgebra (ResidueField R) (Fin i) (ResidueField R)).compLinearMap
    (fun _ ↦ L)).smulRight w

theorem pureTensor_apply (L : CotangentSpace R →ₗ[ResidueField R] ResidueField R)
    (w : Piece R i) (u : Fin i → CotangentSpace R) :
    pureTensor L w u = (∏ j, L (u j)) • w := rfl

theorem Generator.multiplication_eq (h : Generator x d) (hi : d ≤ i)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    multiplication R i = pureTensor h.covector (h.basisVector i) := by
  apply MultilinearMap.ext
  intro u
  change symbol R i (product (representative ∘ u)) = _
  rw [h.symbol_product hi hn,pureTensor_apply]
  simp only [comp_apply,representative_spec]

/-- In arbitrary residue characteristic, one nonterminal layer of dimension
one determines a single hyperplane and every subsequent multiplication tensor. -/
theorem scalar_tail (hd : 1 ≤ d) (hf : (maximalIdeal R ^ d).FG)
    (hr : Module.finrank (ResidueField R) (Piece R d) = 1)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ L : CotangentSpace R →ₗ[ResidueField R] ResidueField R, Surjective L ∧
      (∀ y : maximalIdeal R, Generator y.val d ↔ L ((maximalIdeal R).toCotangent y) ≠ 0) ∧
      ∀ i, d ≤ i → maximalIdeal R ^ i ≠ ⊥ →
        Module.finrank (ResidueField R) (Piece R i) = 1 ∧
        ∃ w : Piece R i, w ≠ 0 ∧ multiplication R i = pureTensor L w := by
  obtain ⟨x,h⟩ := of_rank_one hd hf hr hn
  exact ⟨h.covector,h.covector_onto,h.generator_iff hn,
    fun i hi he ↦ ⟨h.rank_one hi he,h.basisVector i,h.basisVector_ne hi he,
      h.multiplication_eq hi hn⟩⟩

end FiniteHilbert.PrincipalLayer
