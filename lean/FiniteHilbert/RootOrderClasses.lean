import FiniteHilbert.RootOrderCriterion

/-! Fix one regular chart and compare only at its determinant roots. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Segre
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

variable {m : ℕ} {a b : Classes [1,n,2]} {x y : Classes [1,n,m]}

def NumericalMatch (A B : Projection n 2) : Prop :=
  ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, Regular (tensor (pull B LinearMap.id w.toLinearMap)) first ∧
    RootTest A (pull B LinearMap.id w.toLinearMap)

theorem numerical_classes (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) :
    a = b ↔ NumericalMatch A B := by
  rw [class_tensor ha hb,← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb),
    orbit_congruence (surj_of_orbit ha) (surj_of_orbit hb)]
  constructor
  · rintro ⟨w,f,hf⟩
    let P := pull B LinearMap.id w.symm.toLinearMap
    have he (x y) : tensor A x y = tensor P (f x) (f y) := by
      rw [tensor_pull]
      exact (w.symm_apply_apply _).symm.trans (congrArg w.symm (hf x y))
    have hp : Regular (tensor P) first := by
      rw [regular_member,← systems_of_fixed (A := A) he n,← regular_member]
      exact h
    exact ⟨w.symm,hp,(root_iff h hp).mpr ⟨f,he⟩⟩
  rintro ⟨w,g,hg⟩
  obtain ⟨f,hf⟩ := (root_iff h g).mp hg
  refine ⟨w.symm,f,fun x y ↦ ?_⟩
  rw [hf,tensor_pull,LinearEquiv.coe_coe,w.symm_apply_apply]
  rfl

theorem numerical_dual (hx : DualPair a x) (hy : DualPair b y)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (h : Regular (tensor A) first) :
    x = y ↔ NumericalMatch A B := by
  rw [← numerical_classes ha hb h]
  constructor
  · rintro rfl; exact hx.symm.unique hy.symm
  rintro rfl; exact hx.unique hy

end FiniteHilbert.SymSq.Minors
