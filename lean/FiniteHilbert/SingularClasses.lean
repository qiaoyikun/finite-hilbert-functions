import FiniteHilbert.SingularNormal
import FiniteHilbert.TensorEquivalence

/-! Uniqueness in the two Hilbert function diagrams and their complementary profiles. -/
noncomputable section
open HilbertModality FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SingularPencil

open SymSq
variable {n q : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

def row₀ (A : Projection n 2) := member (tensor A) first
def row₁ (A : Projection n 2) := member (tensor A) second

theorem row₀_symm (A : Projection n 2) (x y : Vec n) :
    row₀ A x y = row₀ A y x := congrArg first (tensor_symm A x y)

theorem row₁_symm (A : Projection n 2) (x y : Vec n) :
    row₁ A x y = row₁ A y x := congrArg second (tensor_symm A x y)

theorem rows (A : Projection n 2) (u v : Vec n) :
    values (row₀ A) (row₁ A) u v = tensor A u v := by
  funext i
  fin_cases i <;> rfl

def Singular (A : Projection n 2) := AllSingular (row₀ A) (row₁ A)

theorem essential_iff :
    Essential (row₀ A) (row₁ A) ↔ Function.Injective (tensor A) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro he x hx
    apply he x
    · exact LinearMap.ext fun y ↦ by simp [row₀,member_apply,hx]
    exact LinearMap.ext fun y ↦ by simp [row₁,member_apply,hx]
  intro hh x h₀ h₁
  apply hh x
  refine LinearMap.ext fun y ↦ ?_
  rw [← rows]
  exact values_zero.mpr ⟨DFunLike.congr_fun h₀ y,DFunLike.congr_fun h₁ y⟩

theorem class_of_normal {U : Type*} [AddCommGroup U] [Module ℂ U] {F : U → U → Pair ℂ}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Normal (row₀ A) (row₁ A) F) (k : Normal (row₀ B) (row₁ B) F) : a = b := by
  obtain ⟨w,g,hg⟩ := h.compare k
  exact (class_tensor ha hb).mpr ⟨w,g,g,fun u v ↦ by rw [← rows,← rows,hg]⟩

theorem unique (hn : n = 3 ∨ n = 4)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Singular A) (k : Singular B)
    (hi : Function.Injective (tensor A)) (hj : Function.Injective (tensor B)) : a = b := by
  have he := essential_iff.mpr hi
  have hf := essential_iff.mpr hj
  rcases hn with rfl|rfl
  · exact class_of_normal ha hb
      (AllSingular.normal_three h (row₀_symm A) (row₁_symm A) (by simp [Vec]) he)
      (AllSingular.normal_three k (row₀_symm B) (row₁_symm B) (by simp [Vec]) hf)
  exact class_of_normal ha hb
    (AllSingular.normal_four h (row₀_symm A) (row₁_symm A) (by simp [Vec]) he)
    (AllSingular.normal_four k (row₀_symm B) (row₁_symm B) (by simp [Vec]) hf)

theorem dual_unique {a' b' : Classes [1,n,q]} (hp : DualPair a a') (hq : DualPair b b')
    (hn : n = 3 ∨ n = 4) (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Singular A) (k : Singular B)
    (hi : Function.Injective (tensor A)) (hj : Function.Injective (tensor B)) : a' = b' := by
  obtain rfl := unique hn ha hb h k hi hj
  exact hp.unique hq

end FiniteHilbert.SingularPencil
