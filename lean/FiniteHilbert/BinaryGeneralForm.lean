import FiniteHilbert.BinaryFormShear
import FiniteHilbert.BinaryFormPivot
import FiniteHilbert.TerminalLine

/-!
# General binomial inputs give the same classes after normalization
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

def full (L : HF) (b : ℕ → ℂ) : Form L :=
  ∑ i : Fin (deg L+1), weight (deg L) b i.val • xy L i.val (by omega)

theorem full_entry (b : ℕ → ℂ) (hq : q ≤ deg L) :
    coefficient L (deg L-q) (full L b) = weight (deg L) b q := by
  let i : Fin (deg L+1) := ⟨q,by omega⟩
  rw [full,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,xy_coeff _ hq]
    simp [i]
  · intro j _ hj
    have hn : q ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [xy_coeff _ hq,hn]
  simp

theorem full_zero {b : ℕ → ℂ} :
    full L b = 0 ↔ ∀ i, i ≤ deg L → b i = 0 := by
  constructor
  · intro hz i hi
    have he := full_entry b hi
    rw [hz,map_zero,weight] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (choose_ne hi)
  intro he
  apply Finset.sum_eq_zero
  intro i _
  simp [weight,he i.val (Nat.le_of_lt_succ i.isLt)]

variable {s : ℂ} {f : Move (two L)}

theorem action_coeff (b : ℕ → ℂ) (hf : Acts f (SymSq.transpose (shearAt s)))
    (hq : q ≤ deg L) :
    coefficient L (deg L-q) (action f (full L b)) = coeffAt (deg L) b s q := by
  let T := (coefficient L (deg L-q)).comp (action f).toLinearMap
  change T (full L b) = _
  rw [full,map_sum,coeffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,weight]
  exact congrArg (_ * ·) (shear_coefficient hf _ hq)

theorem monic_normalized {b : ℕ → ℂ} (hf : Acts f (SymSq.transpose (shearAt s)))
    (ha : coeffAt (deg L) b s 0 ≠ 0) :
    monic L (normalizedAt (deg L) b s) = (coeffAt (deg L) b s 0)⁻¹ • action f (full L b) := by
  apply monic_eq
  · have he := action_coeff b hf (Nat.zero_le _)
    rw [Nat.sub_zero] at he
    rw [map_smul,he,smul_eq_mul,inv_mul_cancel₀ ha]
  intro q _ hq
  rw [map_smul,action_coeff b hf hq,smul_eq_mul,weight,normalizedAt]
  field_simp [ha,choose_ne hq]
  ring

theorem normalized_point (h : Shape (two L) 1) {b : ℕ → ℂ} (hb : full L b ≠ 0)
    (ha : coeffAt (deg L) b s 0 ≠ 0) :
    h.point hb = h.point (monic_ne L (normalizedAt (deg L) b s)) := by
  obtain ⟨f,hf⟩ := realize (H := two L) (SymSq.transpose (shearAt s))
  exact (h.point_iff _ _).mpr ⟨f,_,ha,by rw [monic_normalized hf ha,smul_inv_smul₀ ha]⟩

end FiniteHilbert.BinaryForms
