import FiniteHilbert.CubicQuotient
import FiniteHilbert.CubicLeibniz

/-!
# An orbit of dimension three in the Grassmannian of binary cubic pencils
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.CubicPair

variable {a : Space H} {A : LocalModel} (Q : QuotientMap a A)

theorem square (i : Fin 2) {u : Trunc H} (hu : u ∈ plusIdeal H ^ 2) :
    Q.π (truncVar H i) ^ 2 * Q.π u = 0 := by
  rw [← map_pow,← map_mul,show truncVar H i ^ 2 * u = 0 from
    kills_square (H := H) (by decide) i hu,map_zero]

theorem scalar (ha : plane a = relations) : ScalarLinear Q.π := by
  intro D
  obtain ⟨T,hT⟩ := Q.linear_parts D
  let t : Fin 2 → Vec 2 := T
  have h (i : Fin 2) : ∃ u ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = t i 0 • Q.π x + t i 1 • Q.π y + Q.π u := by
    obtain ⟨u,hu,he⟩ := hT i
    refine ⟨u,hu,he.trans ?_⟩
    rw [show lin H (T i) = _ from lin_two (t i),map_add,map_add,map_smul,map_smul]
  obtain ⟨u,hu,hx⟩ := h 0
  obtain ⟨v,hv,hy⟩ := h 1
  have hm : Q.π x * Q.π y * Q.π u = 0 := by
    rw [← map_mul,← map_mul,kill_mixed hu,map_zero]
  obtain ⟨hd,hb,hc⟩ := coefficients D (cubes Q ha) (mixed Q ha)
    (square Q 0 hu) (square Q 1 hv) (square Q 0 hv) hm (separate Q ha)
    (a := t 0 0) (b := t 0 1) (c := t 1 0) (d := t 1 1)
    (by rw [← Algebra.smul_def,← Algebra.smul_def]; exact hx)
    (by rw [← Algebra.smul_def,← Algebra.smul_def]; exact hy)
  refine ⟨t 0 0,?_⟩
  refine (Fin.forall_fin_two (p := fun i ↦
    D (Q.π (truncVar H i)) - t 0 0 • Q.π (truncVar H i) ∈ powerSpace A 2)).mpr ⟨?_,?_⟩
  · rw [hx,hb,zero_smul,add_zero]
    change t 0 0 • Q.π x + Q.π u - t 0 0 • Q.π x ∈ _
    rw [add_sub_cancel_left]
    exact Q.in_square hu
  rw [hy,hc,hd,zero_smul,zero_add]
  change t 1 1 • Q.π y + Q.π v - t 1 1 • Q.π y ∈ _
  rw [add_sub_cancel_left]
  exact Q.in_square hv

theorem orbit (h : Shape H 2) : ∃ a : Classes H, 3 ≤ fiberDimension a := by
  obtain ⟨B,hB,⟨q⟩⟩ := exists_quotient (h.present relations dimension)
  exact scalar_orbit q.π hB q.onto (scalar q (h.plane_present _ _))

end FiniteHilbert.Terminal.CubicPair
