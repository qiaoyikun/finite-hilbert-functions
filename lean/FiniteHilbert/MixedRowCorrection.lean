import FiniteHilbert.RowOfSymmetricForm
import FiniteHilbert.SimultaneousExtension

/-! Adjust the prescribed rows by one common functional to put each in the required row space. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Fintype I]

theorem correct_rows {D : I → E →ₗ[K] Dual K E}
    (hs : ∀ i u v, D i u v = D i v u)
    (hi : ∀ x : I → E, (∀ i, D i (x i) = 0) → ∑ i, x i = 0 → ∀ i, x i = 0)
    {a : I → K} (ha : ∀ i, a i ≠ 0) (f : I → Dual K E) :
    ∃ (g : Dual K E) (v : I → E), ∀ i, f i = D i (v i) + a i • g := by
  obtain ⟨g,hg⟩ := simultaneous_extension (U := fun i ↦ LinearMap.ker (D i)) hi
    (fun i ↦ (a i)⁻¹ • f i)
  have hr (i) : ∃ x, D i x = f i - a i • g := by
    apply (row_iff (hs i) _).mpr
    intro u hu
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hg i u hu,LinearMap.smul_apply,
      smul_smul,mul_inv_cancel₀ (ha i),one_smul,sub_self]
  choose v hv using hr
  exact ⟨g,v,fun i ↦ by rw [hv,sub_add_cancel]⟩

end FiniteHilbert.Segre.Compression
