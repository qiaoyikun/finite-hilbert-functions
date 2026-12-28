import FiniteHilbert.PresentationSection

/-!
# A parameter bound for families of quotients

The input is a polynomial family of linear maps with prescribed
kernels. On a normalized quotient chart one only needs to invert
the frame determinant.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {Ω ι : Type} {x : Ω → ι → ℂ} {H : HF} {u : Marks H}

theorem chart_parameters [Finite ι] (a : Ω → Entry u) (L : Ω → BottomMap H)
    (hk : ∀ t z, wide H (L t) z = 0 ↔ z ∈ (a t).point.J)
    (hp : ∀ z j, PolyOn x (fun t ↦ L t z j)) :
    affineDim (Set.range (fun t ↦ chartCoords (a t))) ≤ affineDim (Set.range x) := by
  let d (t : Ω) := (frame u (rows u (L t))).det
  have hn (t) : GoodFrame u (L t) := by
    refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp ?_))
    intro v w he
    obtain ⟨z,hz⟩ := normalized_surjective (a t).norm.1 (v-w)
    apply sub_eq_zero.mp
    rw [← hz,(a t).norm.2,← hk,wide_eq_frame (a t).norm.1 (a t).norm.2 (hk t),
      hz,Matrix.mulVec_sub,he,sub_self]
  have hd : PolyOn x d :=
    PolyOn.det (M := fun t ↦ frame u (rows u (L t)))
      (polyOn_frame u _ fun j ↦ hp (u j.1) j.2)
  have hl (z j) : PolyOn (invertCoord x d) (fun t ↦ L t z j) := by
    obtain ⟨p,he⟩ := hp z j
    exact (PolyOn.eval (y := x) (fun i ↦ PolyOn.coord (invertCoord x d) (.inl i)) p).congr
      fun t ↦ (he t).symm
  have hz := polyOn_chart (u := u) (J := fun t ↦ (a t).point.J) (q := fun t ↦ (a t).q)
    (L := L) (fun t ↦ (a t).norm.1) (fun t ↦ (a t).norm.2) hk hn
    (PolyOn.coord (invertCoord x d) (.inr ())) hl
  exact (affineDim_param_le (x := fun t ↦ chartCoords (a t))
    (y := invertCoord x d) (fun i ↦ hz i.1 i.2)).trans_eq
      (affineDim_invertCoord (mem_funcs.mpr hd) hn)

end FiniteHilbert.Presentation
