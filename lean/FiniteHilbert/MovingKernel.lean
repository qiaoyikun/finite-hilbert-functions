import FiniteHilbert.Specialization

/-!
# Lifting vectors in a kernel under specialization

Let S be a polynomial family of linear maps, c the special point, and
K = ker S(c). A polynomial family Q, equal to the identity at c, carries K
into every subspace of ker S(z) of dimension dim K. When the kernel jumps
the constructed map vanishes. This permits rank tests on moving kernels
using just the polynomial rank test on the ambient space.
-/

noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert

variable {d : ℕ}

abbrev EndVec (d : ℕ) := Vec d →ₗ[ℂ] Vec d
def PolynomialOperator (S : Law d → EndVec d) :=
  ∀ x i, PolyOn lawCoordinates (fun z ↦ S z x i)

theorem post_linear (f : Law d → Vec d) (h : ∀ i, PolyOn lawCoordinates (fun z ↦ f z i))
    (T : EndVec d) (j : Fin d) : PolyOn lawCoordinates (fun z ↦ T (f z) j) := by
  have he (z) : ∑ i, f z i • basisVector i = f z := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr (f z)
  refine (PolyOn.sum (f := fun z i ↦ f z i * T (basisVector i) j)
    fun i ↦ (h i).mul (PolyOn.const _ _)).congr fun z ↦ ?_
  conv_rhs => rw [← he z, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

namespace MovingKernel

theorem generalized_inverse (f : EndVec d) :
    ∃ g : EndVec d, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r, hr⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨s.comp r, fun x ↦ ?_⟩
  have h : r (f x) = f.rangeRestrict x := DFunLike.congr_fun hr (f.rangeRestrict x)
  rw [LinearMap.comp_apply, h]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

/-- Completing a polynomial family of linear constraints by a projection
gives a square matrix with value one at the distinguished point. -/
theorem complete (S : Law d → EndVec d) (hS : PolynomialOperator S) (c : Law d) :
    ∃ T : Law d → EndVec d, PolynomialOperator T ∧ T c = LinearMap.id ∧
      ∀ z, (LinearMap.ker (S z)).map (T z) ≤ LinearMap.ker (S c) := by
  obtain ⟨g,hg⟩ := generalized_inverse (S c)
  let T := fun z ↦ LinearMap.id + g.comp (S z) - g.comp (S c)
  refine ⟨T, ?_, add_sub_cancel_right _ _, ?_⟩
  · intro x j
    exact ((PolyOn.const _ (x j)).add (post_linear (fun z ↦ S z x) (hS x) g j)).sub
      (PolyOn.const _ _)
  intro z y hy
  obtain ⟨x,hx,rfl⟩ := hy
  change S z x = 0 at hx
  rw [LinearMap.mem_ker]
  simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hx, map_zero, add_zero, map_sub, hg, sub_self]

def liftAt (M : Matrix (Fin d) (Fin d) ℂ) (x : Vec d) := M.det • M.adjugate.mulVec x

theorem liftAt_mem (T : EndVec d) {U K : Submodule ℂ (Vec d)}
    (hle : U.map T ≤ K) (hd : finrank ℂ U = finrank ℂ K)
    {x : Vec d} (hx : x ∈ K) : liftAt (LinearMap.toMatrix' T) x ∈ U := by
  let M := LinearMap.toMatrix' T
  have ht (v : Vec d) : M.mulVec v = T v := by
    simp only [← Matrix.toLin'_apply, M, toLin'_toMatrix']
  change liftAt M x ∈ U
  by_cases h : M.det = 0
  · rw [liftAt, h, zero_smul]
    exact U.zero_mem
  have hi : Function.Injective T := by
    intro u v e
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
      ((ht u).trans (e.trans (ht v).symm))
  have he : U.map T = K := Submodule.eq_of_le_of_finrank_eq hle
    ((Submodule.equivMapOfInjective T hi U).finrank_eq.symm.trans hd)
  rw [← he] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [liftAt, ← ht, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  exact U.smul_mem _ (U.smul_mem _ hy)

theorem lift (S : Law d → EndVec d) (hS : PolynomialOperator S) (c : Law d) :
    ∃ Q : Law d → Vec d → Vec d,
      (∀ x j, PolyOn lawCoordinates (fun z ↦ Q z x j)) ∧
      (∀ x, Q c x = x) ∧
      ∀ z (U : Submodule ℂ (Vec d)), U ≤ LinearMap.ker (S z) →
        finrank ℂ U = finrank ℂ (LinearMap.ker (S c)) →
        ∀ x ∈ LinearMap.ker (S c), Q z x ∈ U := by
  obtain ⟨T,hT,ht,hl⟩ := complete S hS c
  let M := fun z ↦ LinearMap.toMatrix' (T z)
  have hm : ∀ i j, PolyOn lawCoordinates (fun z ↦ M z i j) := by
    intro i j
    simp only [M, LinearMap.toMatrix'_apply]
    exact hT _ _
  refine ⟨fun z ↦ liftAt (M z), ?_, ?_, ?_⟩
  · intro x i
    exact (PolyOn.det hm).mul (PolyOn.sum
      (f := fun z j ↦ (M z).adjugate i j * x j)
      fun j ↦ (PolyOn.adjugate hm i j).mul (PolyOn.const _ _))
  · intro x
    simp [M, ht, liftAt]
  intro z U hU hd x hx
  exact liftAt_mem (T z) ((Submodule.map_mono hU).trans (hl z)) hd hx

end MovingKernel
end FiniteHilbert
