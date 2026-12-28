import FiniteHilbert.DerivationDimension
import FiniteHilbert.QuadraticLocus

/-!
# Infinitesimal action on quadratic relations

An endomorphism T of the generator space acts on a product uv by
(Tu)v + u(Tv). Its preservation of the kernel is exactly what allows
the action to descend to the space of quadratic outputs.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n q : ℕ}

def action (T : Endom n) : Space n →ₗ[ℂ] Space n :=
  lift ((mul n).comp T + (mul n).compl₂ T) (by
    intro x y
    change mul n (T x) y + mul n x (T y) = mul n (T y) x + mul n y (T x)
    rw [mul_symm (T x),mul_symm x,add_comm])

theorem action_mul (T : Endom n) (u v : Vec n) :
    action T (mul n u v) = mul n (T u) v + mul n u (T v) := lift_mul _ _ _ _

theorem action_add (T U : Endom n) : action (T+U) = action T + action U := by
  apply hom_ext
  intro x y
  simp only [LinearMap.add_apply,action_mul,map_add]
  abel

theorem action_smul (c : ℂ) (T : Endom n) : action (c • T) = c • action T := by
  apply hom_ext
  intro x y
  simp only [LinearMap.smul_apply,action_mul,map_smul,smul_add]

theorem action_zero : action (0 : Endom n) = 0 := by
  apply hom_ext
  intro x y
  simp [action_mul]

theorem action_id (z : Space n) : action LinearMap.id z = z+z := by
  have h : action (LinearMap.id : Endom n) = LinearMap.id + LinearMap.id := by
    apply hom_ext
    intro x y
    rw [action_mul]
    rfl
  rw [h]
  rfl

def stabilizer (K : Submodule ℂ (Space n)) : Submodule ℂ (Endom n) where
  carrier := {T | ∀ z ∈ K, action T z ∈ K}
  zero_mem' _ _ := by rw [action_zero,LinearMap.zero_apply]; exact K.zero_mem
  add_mem' {T U} ht hu z hz := by
    rw [action_add,LinearMap.add_apply]
    exact K.add_mem (ht z hz) (hu z hz)
  smul_mem' c T ht z hz := by
    rw [action_smul,LinearMap.smul_apply]
    exact K.smul_mem c (ht z hz)

theorem mem_stabilizer (K : Submodule ℂ (Space n)) (T : Endom n) :
    T ∈ stabilizer K ↔ ∀ z ∈ K, action T z ∈ K := Iff.rfl

theorem id_mem (K : Submodule ℂ (Space n)) : LinearMap.id ∈ stabilizer K := by
  intro z hz
  rw [action_id]
  exact K.add_mem hz hz

theorem stabilizer_pos (hn : 0 < n) (K : Submodule ℂ (Space n)) :
    0 < finrank ℂ (stabilizer K) := by
  refine (finrank_pos_iff (R := ℂ) (M := ↥(stabilizer K))).mpr ?_
  refine ⟨⟨⟨LinearMap.id,id_mem K⟩,0,fun he ↦ ?_⟩⟩
  let i : Fin n := ⟨0,hn⟩
  have hh : LinearMap.id (basisVector i) i = (0 : Endom n) (basisVector i) i :=
    congrArg (fun T : stabilizer K ↦ T.val (basisVector i) i) he
  simp [basisVector] at hh

theorem descends {A : Projection n q} (ha : Function.Surjective A)
    {T : Endom n} (ht : T ∈ stabilizer (LinearMap.ker A)) :
    ∃ S : Endom q, ∀ z, S (A z) = A (action T z) := by
  obtain ⟨f,hf⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  refine ⟨(A.comp (action T)).comp f,fun z ↦ ?_⟩
  have hz : f (A z) - z ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun hf _
  have he := ht _ hz
  rw [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero] at he
  exact he

end FiniteHilbert.SymSq
