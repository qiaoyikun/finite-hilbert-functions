import FiniteHilbert.MirrorPenalty
import FiniteHilbert.AmbientMatrix

/-!
# Recording a prescribed pair even in the presence of a zero eigenvalue
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ V] (C : Transport V ι)

theorem charge_pair (h : Stable A U) (ha : a ≠ 0) :
    let m := finrank ℂ U
    let b := nullity (factor (part h) a)
    let l := nullity (factor (part h) (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      2*(Y.ncard+2*size (part h) false) + (m-nullity (part h)) +
        2*(b^2+l^2) + b+l ≤ 2*(m^2+m) + 4*(b*l)+2 := by
  obtain ⟨Z,hz,hr,hb⟩ := charge C ((h.shifted a).shifted (-a)) false
  obtain ⟨Y,hy,he,hc⟩ := lift_two C h ha hz hr
  refine ⟨Y,hy,he,mirror_add (shifted_rank h a) (paired_rank h ha) ?_ ?_ hc
    ((h.double a).pair_bound ha false) hb⟩
  · rw [restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  have := restricted_rank h
  omega

theorem ambient_pair (A : Module.End ℂ V) (ha : a ≠ 0) :
    let m := finrank ℂ V
    let b := nullity (factor A a)
    let l := nullity (factor A (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A ⊤ Y ∧
      2*(Y.ncard+2*size A false) + finrank ℂ (LinearMap.range A) +
        2*(b^2+l^2) + b+l ≤ 2*(m^2+m) + 4*(b*l)+2 := by
  obtain ⟨Y,hy,he,hc⟩ := charge_pair C (stable_top A) ha
  refine ⟨Y,hy,he,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  rw [shifted_nullity,shifted_nullity,restricted_nullity,
    top_inf_eq,top_inf_eq,top_inf_eq,finrank_top] at hc
  have he := A.finrank_range_add_finrank_ker
  unfold nullity
  omega

end FiniteHilbert.Terminal.Quadrics
