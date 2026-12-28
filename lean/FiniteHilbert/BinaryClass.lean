import FiniteHilbert.BinaryFactors
import FiniteHilbert.RootFrames
import FiniteHilbert.TerminalLine

/-!
# Every algebra with one binary relation has a monic representative
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

def algebra (u : Vec (deg L)) : Classes (two L) :=
  h.point (affine_ne (L := L) u)

@[simp] theorem algebra_perm (u : Vec (deg L)) (σ : Equiv.Perm (Fin (deg L))) :
    algebra h (u ∘ σ) = algebra h u := by
  apply (h.point_iff _ _).mpr
  exact ⟨AlgEquiv.refl,1,one_ne_zero,by rw [one_smul,← affine_perm u σ]; rfl⟩

theorem monic_move {z : Form L} (hz : z ≠ 0) :
    ∃ (f : Move (two L)) (u : Vec (deg L)) (c : ℂ), c ≠ 0 ∧
      action f z = c • affine L u := by
  obtain ⟨x,hx⟩ : ∃ x, sample (H := two L) x z ≠ 0 := by
    by_contra! he
    exact hz (sample_separates fun x ↦ (he x).trans (map_zero _).symm)
  have hn : x ≠ 0 := by
    intro he
    apply hx
    have e : sample (H := two L) 0 = 0 := by
      apply power_ext
      intro y
      rw [sample_power,map_zero,zero_pow (by simp [two,lastDegree])]
      rfl
    rw [he,e]
    rfl
  obtain ⟨g,hg⟩ := first_column hn
  obtain ⟨f,hf⟩ := realize (H := two L) (SymSq.transpose g)
  let c := sample (H := two L) x z
  have hc : c ≠ 0 := hx
  have hm : coefficient L (deg L) (action f z) = c := by
    rw [highest,sample_action hf,SymSq.transpose_transpose]
    exact congrArg (fun y : Vec 2 ↦ sample (H := two L) y z) hg
  obtain ⟨u,hu⟩ := factor (L := L) (c⁻¹ • action f z)
    (by rw [map_smul,hm,smul_eq_mul,inv_mul_cancel₀ hc])
  exact ⟨f,u,c,hc,by rw [← hu,smul_inv_smul₀ hc]⟩

theorem algebra_surjective : Function.Surjective (algebra h) := by
  intro a
  obtain ⟨b,rfl⟩ := classOf_surjective (two L) a
  obtain ⟨z,hz,rfl⟩ := h.exists_line b
  obtain ⟨f,u,c,hc,he⟩ := monic_move (L := L) hz
  exact ⟨u,((h.point_iff hz (affine_ne u)).mpr ⟨f,c,hc,he⟩).symm⟩

end FiniteHilbert.BinaryForms
