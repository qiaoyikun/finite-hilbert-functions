import FiniteHilbert.IsomExtension
import FiniteHilbert.PolynomialLinear

/-!
# Comparing full matrices with radical matrices

Take arbitrary bases, possibly mixing the unit and the radical.
Each coordinate system on algebra isomorphisms is polynomial in
the other. In particular their affine dimensions agree.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Full unital isomorphisms in the specified bases. -/
def fullMatrix (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (e : A.carrier ≃ₐ[ℂ] B.carrier) : κ × ι → ℂ :=
  fun p ↦ V.coord p.1 (e (U p.2))

variable (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)

theorem fullMatrix_eval (a : A.carrier) (L : B.carrier →ₗ[ℂ] ℂ) :
    PolyOn (fullMatrix U V) (fun e ↦ L (e a)) := by
  have hh (i : ι) : PolyOn (fullMatrix U V) (fun e ↦ L (e (U i))) := by
    refine (PolyOn.sum (f := fun e j ↦ fullMatrix U V e (j,i) * L (V j))
      (fun j ↦ (PolyOn.coord _ (j,i)).mul (PolyOn.const _ _))).congr fun e ↦ ?_
    rw [← show L (∑ j, V.repr (e (U i)) j • V j) = L (e (U i)) from
      congrArg L (V.sum_repr _)]
    simp only [map_sum,map_smul,smul_eq_mul,fullMatrix,Basis.coord_apply]
  refine (PolyOn.sum (f := fun (e : A.carrier ≃ₐ[ℂ] B.carrier) i ↦
    U.repr a i * L (e (U i)))
    (fun i ↦ (PolyOn.const _ _).mul (hh i))).congr fun e ↦ ?_
  rw [← show L (e (∑ i, U.repr a i • U i)) = L (e a) from
    congrArg (fun x ↦ L (e x)) (U.sum_repr _)]
  simp only [map_sum,map_smul,smul_eq_mul]

namespace RadicalFrame

open LawIsom
variable {d : ℕ} {b c : Law d} (F : RadicalFrame A b) (G : RadicalFrame B c)

theorem radical_from_full (i : Coeff d) :
    PolyOn (fullMatrix U V) (fun e ↦ F.isoCoords G e i) := by
  simp only [isoCoords,coords,LinearMap.toMatrix'_apply]
  exact fullMatrix_eval U V (F.f _) ((LinearMap.proj i.1).comp G.coord)

omit [Fintype ι] [Fintype κ] in
theorem full_from_radical (i : κ × ι) :
    PolyOn (F.isoCoords G) (fun e ↦ fullMatrix U V e i) := by
  obtain ⟨s,u,h⟩ := F.decompose (U i.2)
  have hpoly := polynomial_linear (lin_poly (PolyOn.coord (F.isoCoords G)) u)
    ((V.coord i.1).comp G.f)
  refine ((PolyOn.const _ (V.coord i.1 (algebraMap ℂ B.carrier s))).add hpoly).congr
    (fun e ↦ ?_)
  rw [fullMatrix,h,map_add,e.commutes,map_add,LinearMap.comp_apply,isoCoords,
    lin_coords,F.map_radical]

include F G in
theorem full_dim : affineDim (Set.range (fullMatrix U V)) = affineDim (space b c) := by
  rw [← F.isoCoords_range G]
  exact le_antisymm (affineDim_param_le (full_from_radical U V F G))
    (affineDim_param_le (radical_from_full U V F G))

end RadicalFrame

end FiniteHilbert
