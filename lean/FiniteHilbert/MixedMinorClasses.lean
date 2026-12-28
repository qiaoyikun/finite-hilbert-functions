import FiniteHilbert.MixedMinorTest
import FiniteHilbert.RootOrderClasses

/-! Match two output or polar algebra classes by a single change on the second pencil. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

variable {m : ℕ} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]}

def MixedMatch (h : Regular (tensor A) first) (B : Projection n 2) (mode : ℂ → Bool) : Prop :=
  ∃ (w : Vec 2 ≃ₗ[ℂ] Vec 2) (g : Regular (tensor (pull B LinearMap.id w.toLinearMap)) first),
    MixedTest h g mode

theorem mixed_match_iff (h : Regular (tensor A) first) (mode : ℂ → Bool) :
    MixedMatch h B mode ↔ NumericalMatch A B := by
  constructor
  · rintro ⟨w,g,hg⟩
    exact ⟨w,g,(mixed_test_iff h g mode).mp hg⟩
  rintro ⟨w,g,hg⟩
  exact ⟨w,g,(mixed_test_iff h g mode).mpr hg⟩

theorem mixed_classes (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) (mode : ℂ → Bool) :
    a = b ↔ MixedMatch h B mode :=
  (numerical_classes ha hb h).trans (mixed_match_iff h mode).symm

theorem mixed_dual (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) (mode : ℂ → Bool) :
    x = y ↔ MixedMatch h B mode :=
  (numerical_dual hx hy ha hb h).trans (mixed_match_iff h mode).symm

end FiniteHilbert.SymSq.Minors
