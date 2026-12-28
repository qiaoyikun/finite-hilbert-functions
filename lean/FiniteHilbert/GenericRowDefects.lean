import FiniteHilbert.GenericLawNullity
import FiniteHilbert.KroneckerRowMatrix

/-! Apply generic nullity simultaneously to all bounded row tests. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}
open Filter

theorem curve_defects {f : ℂ → Projection n 2} (hf : PolynomialCurve (fun t ↦ law (f t)))
    (t : ℂ) (p : ℕ) : ∀ᶠ z in cofinite, ∀ j ≤ p, defect (tensor (f z)) j ≤ defect (tensor (f t)) j := by
  apply (Filter.eventually_all_finite (Set.finite_Iic p)).mpr
  intro j _
  let g := (rowMatrix n j).comp (compressLinear n 2)
  have he (Z : Projection n 2) : finrank ℂ (ker (g (law Z))) = defect (tensor Z) j := by
    have hg : g (law Z) = rowMatrix n j Z := by rw [LinearMap.comp_apply,compress_law]
    rw [hg,row_kernel]
    rfl
  exact (generic_nullity hf g t).mono fun z hz ↦ (he (f z)).ge.trans (hz.trans (he (f t)).le)

end FiniteHilbert.Segre.Kronecker
