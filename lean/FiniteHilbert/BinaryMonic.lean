import FiniteHilbert.BinaryMonomials
import FiniteHilbert.BinaryFactors

/-!
# A monic relation in binomial coordinates

The parameter at index zero is ignored. The pure X coefficient is one.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

def weight (d : ℕ) (t : ℕ → ℂ) (q : ℕ) := (d.choose q : ℂ) * t q

def monic (L : HF) (t : ℕ → ℂ) : Form L :=
  xy L 0 (Nat.zero_le _) +
    ∑ i : Fin (deg L), weight (deg L) t (i.val+1) • xy L (i.val+1) i.isLt

theorem xy_coeff {j} (hj : j ≤ deg L) (hq : q ≤ deg L) :
    coefficient L (deg L-q) (xy L j hj) = if q = j then 1 else 0 := by
  change (dehom L (xy L j hj)).coeff _ = _
  rw [dehom_xy,Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem monic_lead (L : HF) (t : ℕ → ℂ) :
    coefficient L (deg L) (monic L t) = 1 := by
  have h {j} (hj : j ≤ deg L) :
      coefficient L (deg L) (xy L j hj) = if 0 = j then 1 else 0 :=
    xy_coeff hj (Nat.zero_le _)
  simp [monic,h]

theorem monic_ne (L : HF) (t : ℕ → ℂ) : monic L t ≠ 0 := by
  intro h
  have e := monic_lead L t
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem monic_entry (t : ℕ → ℂ) (hp : 0 < q) (hq : q ≤ deg L) :
    coefficient L (deg L-q) (monic L t) = weight (deg L) t q := by
  have he : q-1+1 = q := Nat.sub_add_cancel hp
  let i : Fin (deg L) := ⟨q-1,by omega⟩
  rw [monic,map_add,map_sum,xy_coeff _ hq,if_neg hp.ne',zero_add,Finset.sum_eq_single i]
  · rw [map_smul,xy_coeff _ hq]
    simp [i,he]
  · intro j _ hj
    have hn : q ≠ j.val+1 := fun h ↦ hj (Fin.ext (show j.val = q-1 by omega))
    simp [xy_coeff _ hq,hn]
  simp

theorem monic_eq {z : Form L} {t : ℕ → ℂ} (hl : coefficient L (deg L) z = 1)
    (he : ∀ q, 0 < q → q ≤ deg L → coefficient L (deg L-q) z = weight (deg L) t q) :
    monic L t = z := by
  apply dehom_injective
  ext i
  rcases lt_trichotomy i (deg L) with hi|rfl|hi
  · have hh := (monic_entry (L := L) t (Nat.sub_pos_of_lt hi) (Nat.sub_le _ _)).trans
      (he _ (Nat.sub_pos_of_lt hi) (Nat.sub_le _ _)).symm
    rw [Nat.sub_sub_self hi.le] at hh
    exact hh
  · exact (monic_lead _ _).trans hl.symm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (dehom_le _) hi),
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (dehom_le _) hi)]

def binomialCoordinates (L : HF) (z : Form L) (q : ℕ) :=
  coefficient L (deg L-q) z / (deg L).choose q

theorem choose_ne (hq : q ≤ d) : (d.choose q : ℂ) ≠ 0 :=
  by exact_mod_cast (Nat.choose_pos hq).ne'

theorem monic_coordinates {z : Form L} (hl : coefficient L (deg L) z = 1) :
    monic L (binomialCoordinates L z) = z :=
  monic_eq hl fun _ _ hq ↦ (mul_div_cancel₀ _ (choose_ne hq)).symm

theorem monic_affine (u : Vec (deg L)) :
    monic L (binomialCoordinates L (affine L u)) = affine L u :=
  monic_coordinates (affine_monic u)

end FiniteHilbert.BinaryForms
