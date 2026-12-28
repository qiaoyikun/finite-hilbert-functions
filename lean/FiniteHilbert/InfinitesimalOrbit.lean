import FiniteHilbert.OrbitFrame

/-!
# The infinitesimal action on a bilinear law

For any bilinear law, the differential of the polynomial parametrization
has the same rank as the linear Leibniz equations on endomorphisms.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert
open OrbitParam

variable {d : ℕ}

def leibniz (b : Law d) : Endom d →ₗ[ℂ] Law d where
  toFun T := b.compr₂ T - b.comp T - b.compl₂ T
  map_add' A B := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change (A+B) (b u v) - b ((A+B) u) v - b u ((A+B) v) =
      A (b u v) - b (A u) v - b u (A v) + (B (b u v) - b (B u) v - b u (B v))
    simp only [LinearMap.add_apply,map_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change c • A (b u v) - b (c • A u) v - b u (c • A v) =
      c • (A (b u v) - b (A u) v - b u (A v))
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_sub,smul_sub]

theorem leibniz_apply (b : Law d) (T : Endom d) (u v : Vec d) :
    leibniz b T u v = T (b u v) - b (T u) v - b u (T v) := rfl

abbrev lawDerivations (b : Law d) := LinearMap.ker (leibniz b)

theorem mem_lawDerivations (b : Law d) (T : Endom d) :
    T ∈ lawDerivations b ↔ ∀ u v, T (b u v) = b (T u) v + b u (T v) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h u v
    have he : leibniz b T u v = 0 := by rw [h]; rfl
    rwa [leibniz_apply,sub_sub,sub_eq_zero] at he
  intro h
  exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    rw [leibniz_apply,h,sub_sub,sub_self]
    rfl

namespace OrbitParam
open Tangent

variable {x : Param d}

theorem lawRate_apply (b : Law d) (hx : scale x ≠ 0) (h : Param d) (u v : Vec d) :
    lawRate b x h (matrixMap x u) (matrixMap x v) =
      matrixMap x (leibniz b (adjusted hx h) u v) := by
  have he := rate_identity b x h u v
  rw [← frame_relative hx h v,← frame_relative hx h u,← frame_relative hx h (b u v)] at he
  have hmul (r s : Vec d) :
      product b x (matrixMap x r) (matrixMap x s) = scale x • matrixMap x (b r s) :=
    product_matrix b x r s
  rw [hmul,hmul,← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at he
  rw [he,leibniz_apply,adjusted_apply]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
  abel

theorem rate_zero (b : Law d) (hx : scale x ≠ 0) (h : Param d) :
    lawRate b x h = 0 ↔ leibniz b (adjusted hx h) = 0 := by
  constructor
  · intro hz
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ (frame_bijective hx).1 ?_
    rw [← lawRate_apply b hx,hz]
    exact (map_zero _).symm
  intro hz
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨u,rfl⟩ := (frame_bijective hx).2 u
  obtain ⟨v,rfl⟩ := (frame_bijective hx).2 v
  rw [lawRate_apply b hx,hz]
  exact map_zero _

theorem rate_kernel (b : Law d) (hx : scale x ≠ 0) :
    LinearMap.ker (differential (coefficients b) x) =
      LinearMap.ker ((leibniz b).comp (adjusted hx)) := by
  ext h
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,← rate_zero]
  have he : lawCoordinates (lawRate b x h) = differential (coefficients b) x h :=
    lawCoordinates_lawOfCoordinates _
  rw [← he]
  exact ⟨fun hz ↦ lawCoordinates_injective (hz.trans (show lawCoordinates (0 : Law d) = 0 from rfl).symm),
    fun hz ↦ by rw [hz]; rfl⟩

theorem rate_rank (b : Law d) (hx : scale x ≠ 0) :
    finrank ℂ (LinearMap.range (differential (coefficients b) x)) =
      finrank ℂ (LinearMap.range (leibniz b)) := by
  have hh := (differential (coefficients b) x).finrank_range_add_finrank_ker
  have he := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := Param d)
    (V₂ := Law d) ((leibniz b).comp (adjusted hx))
  rw [rate_kernel b hx] at hh
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (adjusted_surjective hx))] at he
  exact Nat.add_right_cancel (hh.trans he.symm)

end OrbitParam
end FiniteHilbert
