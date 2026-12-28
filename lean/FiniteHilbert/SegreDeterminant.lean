import FiniteHilbert.SegreRealize
import FiniteHilbert.PencilOperator
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-! The determinant of a regular pencil from its block lengths. -/
noncomputable section
open FiniteHilbert.RegularPencil Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

universe u
variable {K U V : Type u} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

def product (L : Blocks K) (r s : K) := (L.map (fun x ↦ (r+s*x.1)^x.2)).prod

theorem det_block (r s t : K) (m : ℕ) :
    LinearMap.det (line (jordan t m) r s) = (r+s*t)^m := by
  let M := toMatrix' (line (jordan t m) r s)
  have he (i j : Fin m) (h : j ≤ i) :
      M i j = if i = j then r+s*t else 0 := by
    unfold M
    rw [
      toMatrix'_apply,line_apply,jordan,add_apply,smul_apply,End.one_apply]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,step,coe_mk,AddHom.coe_mk]
    split_ifs <;> first | (exfalso; simp only [Fin.ext_iff,Fin.le_def] at *; omega) | ring
  have ht : M.BlockTriangular _root_.id := by
    intro i j hij
    change j < i at hij
    rw [he _ _ hij.le,if_neg hij.ne']
  rw [← det_toMatrix',Matrix.det_of_upperTriangular ht]
  simp [show ∀ i, M i i = r+s*t from fun i ↦ (he i i le_rfl).trans (if_pos rfl)]

theorem det_similar (h : Similar T S) (r s : K) :
    LinearMap.det (line T r s) = LinearMap.det (line S r s) := by
  obtain ⟨e,he⟩ := h
  have hg : line S r s = e.toLinearMap.comp ((line T r s).comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    simp only [comp_apply,LinearEquiv.coe_coe,line_apply,map_add,map_smul,he,
      LinearEquiv.apply_symm_apply]
  rw [hg,LinearMap.det_conj]

theorem Records.determinant [FiniteDimensional K U] [IsAlgClosed K]
    (h : Records T L) (r s : K) : LinearMap.det (line T r s) = product L r s := by
  induction L generalizing U with
  | nil =>
    rw [det_eq_one_of_finrank_eq_zero h.dim.symm]
    rfl
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h.pos
    obtain ⟨R,hr,_⟩ := realize hL
    have hs : Records ((jordan a m).prodMap R) ((a,m)::L) :=
      (jordan_record a hm).prod hr
    rw [det_similar ((h.similar_iff hs).mpr (.refl _)),
      show line ((jordan a m).prodMap R) r s =
        (line (jordan a m) r s).prodMap (line R r s) from rfl,
      det_prodMap,det_block,ih hr]
    rfl

end FiniteHilbert.Segre
