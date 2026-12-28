import FiniteHilbert.TerminalExtend
import FiniteHilbert.TerminalPlanes

/-!
# Pulling back a terminal ideal along a map of the last layer

Extending by the identity suffices for linear quotient charts.
There is no need for the extension to respect multiplication.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
namespace Shape

variable (h : Shape H r)
include h

theorem prolong_mem {a b : Space H} {T : W H →ₗ[ℂ] W H}
    (he : ∀ z, z ∈ plane b ↔ T z ∈ plane a) (x : Trunc H) :
    prolong T x ∈ a.J ↔ x ∈ b.J := by
  have hm (hx : x ∈ W H) : prolong T x ∈ a.J ↔ x ∈ b.J := by
    let z : W H := ⟨x,hx⟩
    change prolong T z.val ∈ a.J ↔ z.val ∈ b.J
    rw [prolong_val]
    exact (he z).symm
  constructor
  · intro hx
    have hy := (h.subspace a.mem).1 hx
    rw [prolong_apply] at hy
    exact (hm (((W H).add_mem_iff_left (Submodule.coe_mem _)).mp hy)).mp hx
  intro hx
  exact (hm ((h.subspace b.mem).1 hx)).mpr hx

theorem aug_prolong (T : W H →ₗ[ℂ] W H) (x : Trunc H) :
    aug H (prolong T x) = aug H x := by
  have hz (z : W H) : aug H z.val = 0 :=
    (aug_zero_iff _ _).mpr (Ideal.pow_le_self (by have := h.degree; omega : lastDegree H ≠ 0)
      z.property)
  rw [prolong_apply,map_add,hz,add_zero]

theorem pullback_kernel {a b : Space H} {T : W H →ₗ[ℂ] W H}
    (he : ∀ z, z ∈ plane b ↔ T z ∈ plane a)
    {L : BottomMap H} (hk : ∀ x, wide H L x = 0 ↔ x ∈ a.J) (x : Trunc H) :
    wide H (L.comp (prolong T)) x = 0 ↔ x ∈ b.J := by
  have hw : wide H (L.comp (prolong T)) x = wide H L (prolong T x) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [wide_zero,wide_zero,h.aug_prolong]
    | succ j => rfl
  rw [hw,hk,h.prolong_mem he]

end Shape

end FiniteHilbert.Terminal
