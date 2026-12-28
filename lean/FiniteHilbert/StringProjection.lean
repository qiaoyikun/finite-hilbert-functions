import FiniteHilbert.Projection
import FiniteHilbert.MiddleRules
import FiniteHilbert.StringSubspaces

/-! Cutting the last degree off a short binary presentation. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.TwoStrings

variable {a b d e m : ℕ} (B : Frame e b d) (D : Frame a a m)

def forget : Vec d →ₗ[ℂ] Vec m :=
  B.constr ℂ (Sum.elim (fun i ↦ P D i.val) (fun i ↦ Y D (single 2) i.val))

theorem forgetP (he : a ≤ e) (i : ℕ) : forget B D (P B i) = P D i := by
  by_cases hi : i < e
  · simp only [P, dif_pos hi, forget, Basis.constr_basis, Sum.elim_inl]
  rw [P_zero B (by omega),map_zero,P_zero D (by omega)]

theorem forgetY (he : a ≤ e) (hb : a ≤ b) (L : Rule) (k i : ℕ) :
    forget B D (Y B L i) = Y D (single k) i := by
  by_cases hi : i < b
  · rw [Y, dif_pos hi]
    change _ = Y D (single 2) i
    rw [forget, Basis.constr_basis]
    rfl
  rw [Y_end B L (by omega),map_smul,forgetP B D he, P_zero D (by omega),smul_zero,
    Y_stop D rfl (by omega)]

theorem forget_onto (he : a ≤ e) (hb : a ≤ b) : Function.Surjective (forget B D) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← D.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i|i,rfl⟩
  · exact ⟨P B i.val,(forgetP B D he _).trans (P_fin _ _)⟩
  · exact ⟨Y B (single 2) i.val,(forgetY B D he hb _ 2 _).trans (Y_fin _ _ _)⟩

theorem forget_kernel {L : Rule} (he : a ≤ e) (hb : a ≤ b) (h : Valid e b L) :
    LinearMap.ker (forget B D) = powerFromOne (law B L) a := by
  rw [power_cut B h]
  have hl : cut B a a ≤ LinearMap.ker (forget B D) := by
    apply cut_le B L
    · intro i hi _
      rw [LinearMap.mem_ker, forgetP B D he, P_zero D hi]
    · intro i hi _
      rw [LinearMap.mem_ker, forgetY B D he hb L 2, Y_stop D rfl hi]
  have hr := (forget B D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (forget_onto B D he hb),finrank_top,
    finrank_eq_card_basis D,finrank_eq_card_basis B] at hr
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at hr
  exact (Submodule.eq_of_le_of_finrank_eq hl (by rw [cut_rank]; omega)).symm

theorem forget_projects {k : ℕ} {L : Rule} (he : a ≤ e) (hb : a ≤ b)
    (h : Valid e b L) (hk : 2 ≤ k) (ht : L.terms = [.pure (k-1) 1]) :
    Projects (law B L) (law D (single k)) a (forget B D) := by
  refine ⟨forget_onto B D he hb, ?_,forget_kernel B D he hb h⟩
  have hh : Valid a a (single k) := valid_single (by omega) (by omega) hk
  have hp (i j : Idx e b) : forget B D (law B L (B i) (B j)) =
      law D (single k) (forget B D (B i)) (forget B D (B j)) := by
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [← P_fin B, ← Y_fin B L, pp, py B L h, yp B L h, yy B L h,
        forgetP B D he, forgetY B D he hb L k, py D _ hh,yp D _ hh,yy D _ hh]
    simp [square,ht,value,single,forgetP B D he]
  intro x y
  rw [← B.sum_repr x, ← B.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,hp]

end FiniteHilbert.TwoStrings
