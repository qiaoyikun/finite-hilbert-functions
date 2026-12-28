import FiniteHilbert.RegularMinorCriterion
import FiniteHilbert.SingularMinorCriterion

/-! A complete test for quaternary pencils up to complex isomorphism. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Projection 4 2} {x y : Classes [1,4,2]}

def SameData (A B : Projection 4 2) := Matches A B 2 ∧ Matches A B 3 ∧ Matches A B 4

theorem classes_iff (ha : law A ∈ orbit x) (hb : law B ∈ orbit y) :
    x = y ↔ SameData A B := by
  constructor
  · intro h
    have he := (class_tensor ha hb).mp h
    exact ⟨of_tensor he 2,of_tensor he 3,of_tensor he 4⟩
  rintro ⟨h₂,h₃,h₄⟩
  by_cases hx : x ∈ SingularPencil.locus 4
  · have hy : y ∈ SingularPencil.locus 4 := by
      rwa [← top_singular hb,← width_top_zero,← h₄.1,width_top_zero,top_singular ha]
    exact singular_unique ha hb hx hy h₂ h₃
  exact regular_unique ha hb hx h₂.1 h₃.1 h₄

theorem tensor_iff (ha : Function.Surjective A) (hb : Function.Surjective B) :
    TensorEquiv A B ↔ SameData A B := by
  let a : Locus [1,4,2] := ⟨_,SymSq.mem (by decide) (by decide) ha⟩
  let b : Locus [1,4,2] := ⟨_,SymSq.mem (by decide) (by decide) hb⟩
  have ha' : law A ∈ orbit (ofLaw a) := law_in_orbit a
  have hb' : law B ∈ orbit (ofLaw b) := law_in_orbit b
  exact (class_tensor ha' hb').symm.trans (classes_iff ha' hb')

theorem simultaneous (ha : Function.Surjective A) (hb : Function.Surjective B) :
    SameData A B ↔ ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2,
      ∀ k, (system A k).map (change w).toLinearMap = system B k := by
  constructor
  · exact fun h ↦ covariance ((tensor_iff ha hb).mpr h)
  rintro ⟨w,hw⟩
  exact ⟨Projective.matches ⟨w,hw 2⟩,Projective.matches ⟨w,hw 3⟩,Projective.matches ⟨w,hw 4⟩⟩

theorem dual_classes_iff {u v : Classes [1,4,8]}
    (ha : law A ∈ orbit x) (hb : law B ∈ orbit y) (hu : DualPair x u) (hv : DualPair y v) :
    u = v ↔ SameData A B := by
  obtain ⟨i,rfl⟩ := diagram.surjective x
  obtain ⟨j,rfl⟩ := diagram.surjective y
  rw [hu.unique (dual_pair i),hv.unique (dual_pair j),← classes_iff ha hb]
  simp

end FiniteHilbert.Segre.Four.Probe
