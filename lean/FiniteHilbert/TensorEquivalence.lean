import FiniteHilbert.SimultaneousCongruence
import FiniteHilbert.DualClasses

/-! Any number of quadrics, including systems with no nonsingular member. -/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q : ℕ} {A B : Projection n q} {a b : Classes [1,n,q]}

def tensor (A : Projection n q) : Product n (Vec q) := (mul n).compr₂ A

theorem tensor_apply (A : Projection n q) (x y : Vec n) :
    tensor A x y = A (mul n x y) := rfl

theorem tensor_symm (A : Projection n q) (x y : Vec n) :
    tensor A x y = tensor A y x := by rw [tensor_apply,mul_symm,tensor_apply]

theorem orbit_congruence (ha : Function.Surjective A) (hb : Function.Surjective B) :
    law B ∈ lawOrbit (law A) ↔
    ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (g : Vec n ≃ₗ[ℂ] Vec n),
      ∀ x y, w (tensor A x y) = tensor B (g x) (g y) := by
  constructor
  · intro ho
    obtain ⟨g,hg⟩ := ker_of_orbit ha ho
    obtain ⟨w,hw⟩ := change_output (B := B.comp (act g).toLinearMap) ha
      (hb.comp (act g).surjective) (SetLike.ext fun z ↦ hg z)
    refine ⟨w,g,fun x y ↦ ?_⟩
    rw [tensor_apply,hw,LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul,tensor_apply]
  rintro ⟨w,g,he⟩
  have hm : w.toLinearMap.comp A = B.comp (act g).toLinearMap := by
    apply hom_ext
    intro x y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act_mul]
    exact he x y
  apply orbit_of_ker ha hb g
  intro z
  rw [← w.map_eq_zero_iff]
  change w.toLinearMap.comp A z = 0 ↔ _
  rw [hm]
  rfl

def TensorEquiv (A B : Projection n q) : Prop :=
  ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (u v : Vec n ≃ₗ[ℂ] Vec n),
    ∀ x y, w (tensor A x y) = tensor B (u x) (v y)

theorem orbit_tensor (ha : Function.Surjective A) (hb : Function.Surjective B) :
    law B ∈ lawOrbit (law A) ↔ TensorEquiv A B := by
  rw [orbit_congruence ha hb]
  constructor
  · rintro ⟨w,g,he⟩
    exact ⟨w,g,g,he⟩
  rintro ⟨w,u,v,he⟩
  obtain ⟨g,hg⟩ := Congruence.symmetrize (tensor B) (tensor_symm B) u v
    (fun x y ↦ by rw [← he,← he,tensor_symm])
  exact ⟨w,g,fun x y ↦ (he x y).trans (hg x y)⟩

theorem class_tensor (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) :
    a = b ↔ TensorEquiv A B := by
  rw [← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb)]
  constructor
  · rintro rfl
    exact lawOrbit_trans (lawOrbit_symm ha) hb
  intro ho
  simpa only [ofLaw_rep] using (ofLaw_eq_iff (rep a) (rep b)).mpr
    (lawOrbit_trans (lawOrbit_trans ha ho) (lawOrbit_symm hb))

end FiniteHilbert.SymSq
