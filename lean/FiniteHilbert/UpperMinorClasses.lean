import FiniteHilbert.RegularMinorClasses

/-! The upper-half test directly on both sets of isomorphism classes. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

variable {m : ℕ} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]}

def UpperMatch (A B : Projection n 2) (w : Vec 2 ≃ₗ[ℂ] Vec 2) : Prop :=
  ∀ k ≤ n, n ≤ 2*k → (system A k).map (change w).toLinearMap = system B k

theorem UpperMatch.all {w : Vec 2 ≃ₗ[ℂ] Vec 2} (h : UpperMatch A B w)
    (hg : ¬ Singular B) (k : ℕ) :
    (system A k).map (change w).toLinearMap = system B k := by
  obtain ⟨f,hf⟩ := (fixed_iff hg w).mp h
  exact maps_of_transport hf k

theorem upper_classes (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ locus n) :
    a = b ↔ ∃ w, UpperMatch A B w :=
  (class_tensor ha hb).trans (finite_test (mt (in_locus hb).mpr hg))

theorem upper_dual (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ locus n) :
    x = y ↔ ∃ w, UpperMatch A B w := by
  rw [← upper_classes ha hb hg,classes_iff ha hb hg,dual_classes_iff hx hy ha hb hg]

end FiniteHilbert.SymSq.Minors
