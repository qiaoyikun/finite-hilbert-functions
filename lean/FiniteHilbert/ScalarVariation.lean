import FiniteHilbert.CoordinateVariation

/-!
# Relations with values in the last power

If a relation takes a word to a multiple of a word in the last nonzero
degree, differentiation of any proper multiple is automatic. The same
argument applies in any embedding dimension.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Variation
variable {n d e : ℕ} {β : Law d} {W : Powers n → Vec d} {I : Type} {B : Basis I ℂ (Vec d)}

theorem top_kill (he : powerFromOne β e = ⊥) (hp : 0 < e)
    (v : Vec d) {z : Vec d} (hz : z ∈ powerFromOne β (e-1)) : β v z = 0 := by
  have h := law_mul_mem v hz
  rwa [Nat.sub_add_cancel hp,he,Submodule.mem_bot] at h

namespace Chart
variable (C : Chart β W B) {u : Images n d} {m k t : Powers n}

theorem agree_multiple (he : powerFromOne β e = ⊥) (hp : 0 < e)
    (hm : m ≠ 0) (hk : k ≠ 0)
    (hu : C.Agree u m) (ht : C.Agree u t) (hd : degree t = e)
    {c : ℂ} (h : W m = c • W t) : C.Agree u (m+k) := by
  obtain ⟨hw,hv⟩ := C.filtration u (m := t) (t := e-1) (by omega)
  rw [Agree,← C.mul hm hk,C.product hm hk,← show C.extend u (W m) = _ from hu,
    h,map_smul (C.extend u),show C.extend u (W t) = _ from ht]
  rw [C.comm _ (W k),top_kill he hp _ (Submodule.smul_mem _ _ hw),map_zero,
    C.comm _ (W k),top_kill he hp _ (Submodule.smul_mem _ _ hv),
    C.comm _ (vary β W k u),top_kill he hp _ (Submodule.smul_mem _ _ hw),zero_add]

end Chart

theorem basis_image (B : Basis I ℂ (Vec d)) (f : Vec d →ₗ[ℂ] Vec d)
    {S : Submodule ℂ (Vec d)} (h : ∀ i, f (B i) ∈ S) (v : Vec d) : f v ∈ S := by
  have hl : ⊤ ≤ S.comap f := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hl Submodule.mem_top
end FiniteHilbert.Variation
