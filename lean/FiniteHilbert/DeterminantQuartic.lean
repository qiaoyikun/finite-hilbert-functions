import FiniteHilbert.SegreQuartic
import FiniteHilbert.BinaryInvariantForm

/-! Reading a product of four linear factors as a socle functional. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

def coeffs (u : Vec 4) : ℕ → ℂ := binomialCoordinates (suffix 4) (affine _ u)

def fromRoots (u : Vec 4) : Q :=
  ⟨1,coeffs u 1,coeffs u 2,coeffs u 3,coeffs u 4⟩

theorem monic_quartic (u : Vec 4) :
    quartic.map u = atOutput (d := 4) (by decide) (coeffs u) := by
  refine congrArg (duality (d := 4) (by decide)).dual
    (show (relationDiagram (d := 4) (by decide)).map u = atRelation _ _ from ?_)
  change algebra (single (d := 4) (by decide)) u = atRelation _ _
  unfold algebra atRelation
  congr 1
  exact (monic_affine (L := suffix 4) u).symm

theorem presented_quartic (u : Vec 4) :
    Has (quartic.map u).out.val (fromRoots u) := by
  rw [monic_quartic]
  obtain ⟨x,y,h⟩ := output_presented (d := 4) (by decide) (coeffs u)
  refine ⟨x,y,x^4,h.gen,by simp [fromRoots],?_,?_,?_,?_⟩
  · simpa [fromRoots,Algebra.smul_def] using h.top 3 1 (by decide) rfl
  · simpa [fromRoots,Algebra.smul_def] using h.top 2 2 (by decide) rfl
  · simpa [fromRoots,Algebra.smul_def] using h.top 1 3 (by decide) rfl
  · simpa [fromRoots,Algebra.smul_def] using h.top 0 4 (by decide) rfl

theorem coeffs_product (u : Vec 4) (s : ℂ) :
    coeffAt 4 (coeffs u) s 0 = ∏ i, (1 + s*u i) := by
  have he := sample_full (suffix 4) (coeffs u) s
  rw [deg_suffix (by decide : 2 ≤ 4)] at he
  rw [← he,coeffs,full_coordinates,affine,Terminal.sample_product]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine (dot_two (tip (u i)) ![1,s]).trans ?_
  change 1 * 1 + u i*s = 1 + s*u i
  ring

theorem line_coeffs (b : ℕ → ℂ) (s : ℂ) :
    coeffAt 4 b s 0 = b 0 + 4*s*b 1 + 6*s^2*b 2 + 4*s^3*b 3 + s^4*b 4 := by
  norm_num [coeffAt,Fin.sum_univ_succ,Nat.choose]
  ring

theorem root_value (u : Vec 4) (s : ℂ) :
    ((fromRoots u).shear s).a = ∏ i, (1 + s*u i) := by
  have h0 := coeffs_product u 0
  rw [line_coeffs] at h0
  simp at h0
  rw [← coeffs_product,line_coeffs,h0]
  rfl

end FiniteHilbert.Segre.Four
