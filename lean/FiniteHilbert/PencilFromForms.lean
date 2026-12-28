import FiniteHilbert.PresentedRatio

/-! Transport a symmetric pair and its presentation to standard coordinates. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}

structure Pair (V : Type) [AddCommGroup V] [Module ℂ V] where
  base : Form V
  next : Form V
  base_swap : ∀ x y, base x y = base y x
  next_swap : ∀ x y, next x y = next y x

variable (P : Pair V) (e : Vec n ≃ₗ[ℂ] V)

def Pair.product : SymSq.Product n (Vec 2) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![P.base (e x) (e y),P.next (e x) (e y)])
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)

theorem Pair.swap (x y : Vec n) : P.product e x y = P.product e y x := by
  change ![P.base (e x) (e y),P.next (e x) (e y)] = ![P.base (e y) (e x),P.next (e y) (e x)]
  rw [P.base_swap (e x),P.next_swap (e x)]

def Pair.projection : Projection n 2 := SymSq.lift (P.product e) (P.swap e)

theorem Pair.tensor_eq (x y : Vec n) : tensor (P.projection e) x y =
    ![P.base (e x) (e y),P.next (e x) (e y)] := SymSq.lift_mul (P.product e) (P.swap e) x y

theorem Pair.regular (hi : Function.Injective P.base) : Regular (tensor (P.projection e)) first := by
  have hh : Function.Injective (member (tensor (P.projection e)) first) := by
    intro x y he
    apply e.injective
    apply hi
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    have hh := DFunLike.congr_fun he w
    rw [member_apply,member_apply,P.tensor_eq,P.tensor_eq] at hh
    exact hh
  exact ⟨hh,(injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hh⟩

theorem Pair.present {T : End ℂ U} (hp : Presents T P.base P.next) :
    Presents T (member (tensor (P.projection e)) first) (member (tensor (P.projection e)) second) := by
  obtain ⟨F,f,hf,hg⟩ := hp
  refine ⟨F,f.comp e.toLinearMap,fun x y ↦ ?_,fun x y ↦ ?_⟩
  · rw [member_apply,P.tensor_eq]
    exact hf _ _
  rw [member_apply,P.tensor_eq]
  exact hg _ _

end FiniteHilbert.Segre.Deformation
