import FiniteHilbert.SingularClasses

/-! The essential singular pencil of four variables in the radical basis u,v,w,z,p,q. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def product : Product 4 (Vec 2) :=
  LinearMap.mk₂ ℂ (fun a b ↦ ![a 0*b 1+a 1*b 0+a 3*b 3,a 0*b 2+a 2*b 0])
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)
    (by intros; funext i; fin_cases i <;> simp <;> ring)

theorem product_symm (a b : Vec 4) : product a b = product b a := by
  funext i
  fin_cases i <;> simp [product] <;> ring

def model : Projection 4 2 := lift product product_symm

theorem tensor_model (a b : Vec 4) :
    tensor model a b = ![a 0*b 1+a 1*b 0+a 3*b 3,a 0*b 2+a 2*b 0] :=
  lift_mul product product_symm a b

theorem onto : Function.Surjective model := by
  intro u
  refine ⟨mul 4 ![1,0,0,0] ![0,u 0,u 1,0],?_⟩
  rw [← tensor_apply,tensor_model]
  funext i
  fin_cases i <;> simp

theorem essential : Function.Injective (tensor model) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have he (b : Vec 4) (i : Fin 2) : tensor model a b i = 0 := by rw [ha]; rfl
  have h₀ := he ![0,1,0,0] 0
  have h₁ := he ![1,0,0,0] 0
  have h₂ := he ![1,0,0,0] 1
  have h₃ := he ![0,0,0,1] 0
  simp [tensor_model] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem singular : Singular model := by
  have hl : Link (row₀ model) (row₁ model) ![0,0,1,0] ![0,1,0,0] := by
    constructor
    · apply LinearMap.ext
      intro a
      simp [row₀,Congruence.member_apply,tensor_model,RegularPencil.first]
    · apply LinearMap.ext
      intro a
      simp [row₁,Congruence.member_apply,tensor_model,RegularPencil.second]
    · apply LinearMap.ext
      intro a
      simp [row₀,row₁,Congruence.member_apply,tensor_model,RegularPencil.first,RegularPencil.second]
    · intro h
      have hh := DFunLike.congr_fun h ![1,0,0,0]
      simp [row₁,Congruence.member_apply,tensor_model,RegularPencil.second] at hh
  exact fun _ _ h ↦ hl.singular h

end FiniteHilbert.SingularPencil.FourVariables
