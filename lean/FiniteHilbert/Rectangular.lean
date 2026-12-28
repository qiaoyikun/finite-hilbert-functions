import FiniteHilbert.Specialization

/-!
# Polynomially moving the kernel of a surjection

A right inverse at the special point gives a square minor. Multiply the
usual formula for projection to the kernel by its determinant twice.
Thus the transported vectors vanish together wherever the minor drops rank.
-/

noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert

variable {Ω ι M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ} {x : Ω → ι → ℂ}

theorem poly_dual {f : Ω → Vec d} (h : ∀ i, PolyOn x (fun z ↦ f z i))
    (l : Vec d →ₗ[ℂ] ℂ) : PolyOn x (fun z ↦ l (f z)) := by
  have he (z) : ∑ i, f z i • basisVector i = f z := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (f z)
  refine (PolyOn.sum (f := fun z i ↦ f z i * l (basisVector i))
    fun i ↦ (h i).mul (PolyOn.const _ _)).congr fun z ↦ ?_
  conv_rhs => rw [← he z,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem move_surjective_kernel (S : Ω → M →ₗ[ℂ] Vec d)
    (hS : ∀ v i, PolyOn x (fun z ↦ S z v i)) (c : Ω) (hc : Function.Surjective (S c)) :
    ∃ Q : Ω → M → M, (∀ v (l : M →ₗ[ℂ] ℂ), PolyOn x (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ LinearMap.ker (S c), Q c v = v) ∧
      ∀ z, (∀ v, Q z v = 0) ∨ (Function.Surjective (S z) ∧ ∀ v, S z (Q z v) = 0) := by
  obtain ⟨s,hs⟩ := (S c).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  let A := fun z ↦ LinearMap.toMatrix' ((S z).comp s)
  have ha : ∀ i j, PolyOn x (fun z ↦ A z i j) := by
    intro i j
    simp only [A,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact hS _ _
  let f := fun z v ↦ s ((A z).adjugate *ᵥ v)
  have he (z v) : S z (f z v) = (A z).det • v := by
    change (S z).comp s ((A z).adjugate *ᵥ v) = _
    have hr (w : Vec d) : (S z).comp s w = A z *ᵥ w := by
      simp only [← Matrix.toLin'_apply,A,toLin'_toMatrix']
    rw [hr,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  refine ⟨fun z v ↦ (A z).det • ((A z).det • v - f z (S z v)),?_,?_,?_⟩
  · intro v l
    have hp : PolyOn x (fun z ↦ l (f z (S z v))) := by
      apply poly_dual (f := fun z ↦ (A z).adjugate *ᵥ S z v) _ (l.comp s)
      intro i
      exact PolyOn.sum (f := fun z j ↦ (A z).adjugate i j * S z v j)
        fun j ↦ (PolyOn.adjugate ha i j).mul (hS _ _)
    simp only [map_smul,map_sub,smul_eq_mul]
    exact (PolyOn.det ha).mul (((PolyOn.det ha).mul (PolyOn.const _ _)).sub hp)
  · intro v hv
    simp [A,hs,f,LinearMap.mem_ker.mp hv]
  intro z
  by_cases hz : (A z).det = 0
  · exact Or.inl fun v ↦ by simp [hz]
  right
  constructor
  · exact fun v ↦ ⟨(A z).det⁻¹ • f z v,by rw [map_smul,he,inv_smul_smul₀ hz]⟩
  intro v
  rw [map_smul,map_sub,map_smul,he,sub_self,smul_zero]

end FiniteHilbert
