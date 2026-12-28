import FiniteHilbert.MatrixLetters
import FiniteHilbert.OperatorField

/-!
# Change of coordinates for the operator on letters
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ} {T : Square n} {k : Subfield ℂ}

theorem letters_onto (D : Module.End ℂ (Vec n)) : ∃ T : Square n, letters T = D := by
  refine ⟨fun i ↦ D (basisVector i), LinearMap.ext fun x ↦ ?_⟩
  rw [letters_apply]
  conv_rhs => rw [← sum_basis x]
  rw [map_sum]
  simp only [map_smul]

theorem letter_change {S : Square n} {σ : ℂ ≃+* ℂ}
    (h : ∀ i j, σ (T i j) = S i j) (v : Vec n) :
    σ ∘ letters T v = letters S (σ ∘ v) := by
  funext j
  simp only [Function.comp_apply,letters_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_sum,map_mul,h]

theorem letters_fixed (T : Square n) (σ : ℂ ≃+* ℂ) (h : Fixes k (entries T) σ) :
    (vectorTransport n).commutes (letters T) σ :=
  letter_change (fun i j ↦ h.2 _ ⟨(i,j),rfl⟩)

theorem eigen_letter_change {S : Square n} {σ : ℂ ≃+* ℂ}
    (h : ∀ i j, σ (T i j) = S i j) {v : Vec n} {a : ℂ}
    (he : letters T v = a • v) :
    letters S (σ ∘ v) = σ a • (σ ∘ v) := by
  rw [← letter_change h,he]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]

theorem simple_letter {v : Vec n} (b : Basis (Fin n) ℂ (Vec n)) {d : Vec n}
    (hd : Function.Injective d) (hb : ∀ i, letters T (b i) = d i • b i)
    (i : Fin n) (hv : letters T v = d i • v) :
    ∃ a : ℂ, v = a • b i := by
  have he (j : Fin n) (w : Vec n) :
      b.coord j (letters T w) = d j * b.coord j w := by
    have hr : (b.coord j).comp (letters T) = d j • b.coord j := by
      apply b.ext
      intro l
      rw [LinearMap.comp_apply,hb,map_smul,LinearMap.smul_apply,Basis.coord_apply,
        Basis.repr_self_apply]
      split
      · subst l
        rfl
      simp
    exact DFunLike.congr_fun hr w
  refine ⟨b.coord i v,b.ext_elem_iff.mpr fun j ↦ ?_⟩
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self_apply]
  split
  · subst j
    rw [smul_eq_mul,mul_one,Basis.coord_apply]
  rename_i hij
  have hh := he j v
  rw [hv,map_smul,smul_eq_mul] at hh
  rw [smul_zero]
  exact (mul_eq_mul_right_iff.mp hh).resolve_left (hd.ne hij)

end FiniteHilbert.Terminal.Flow
