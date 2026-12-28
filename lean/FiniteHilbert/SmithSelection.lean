import FiniteHilbert.SmithIndex

/-! Complete selected Smith factors by one cutoff power per missing index. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {L : Submodule K[X] (Col K n)} {j k : ℕ}

theorem select_product (d : Fin n → K[X]) (hd : ∀ i, d i ∣ X^j)
    (I : Fin k → Fin n) (hi : Function.Injective I) :
    (∏ i, d i) ∣ X^(j*(n-k)) * ∏ a, d (I a) := by
  let S := Finset.univ.image I
  have hc : Sᶜ.card = n-k := by
    rw [Finset.card_compl,Finset.card_image_of_injective _ hi,Finset.card_univ,
      Fintype.card_fin,Fintype.card_fin]
  have hp : (∏ i ∈ S, d i) = ∏ a, d (I a) := Finset.prod_image hi.injOn
  have hf : (∏ i ∈ Sᶜ, d i) ∣ ∏ _i ∈ Sᶜ, (X : K[X])^j :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hd i
  rw [Finset.prod_const,hc,← pow_mul] at hf
  rw [← Finset.prod_mul_prod_compl S d,hp,mul_comm]
  exact mul_dvd_mul hf (dvd_refl _)

theorem Cutoff.select (h : Cutoff L j) (b : Basis (Fin n) K[X] (Col K n))
    (I : Fin k → Fin n) (hi : Function.Injective I) :
    X ^ finrank K (Col K n ⧸ L) ∣ X^(j*(n-k)) *
      ∏ a, Submodule.smithNormalFormCoeffs b h.rank (I a) :=
  (h.product b).dvd'.trans (select_product _ (h.divides b) I hi)

end FiniteHilbert.PencilIndex
