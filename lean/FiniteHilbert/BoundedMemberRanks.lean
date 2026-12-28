import FiniteHilbert.LinearLawRank
import FiniteHilbert.RectangularOrder
import FiniteHilbert.RegularSystems

/-! An upper bound on the rank of every member survives rectangular restriction. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}

def rankAtMost (A : Projection n q) (b : ℕ) : Prop :=
  ∀ l : Dual ℂ (Vec q), finrank ℂ (LinearMap.range (member (tensor A) l)) ≤ b

def memberLinear (n : ℕ) (l : Dual ℂ (Vec q)) :
    Projection n q →ₗ[ℂ] Vec n →ₗ[ℂ] Dual ℂ (Vec n) where
  toFun A := member (tensor A) l
  map_add' A B := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    simp only [member_apply,tensor_apply,LinearMap.add_apply,map_add]
  map_smul' c A := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    simp only [member_apply,tensor_apply,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem rankAtMost.pull (h : rankAtMost A b) (f : Vec m →ₗ[ℂ] Vec n)
    (g : Vec q →ₗ[ℂ] Vec p) : rankAtMost (SymSq.pull A f g) b := by
  intro l
  let T := member (tensor A) (l.comp g)
  have he : member (tensor (SymSq.pull A f g)) l = f.dualMap.comp (T.comp f) := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [member_apply,tensor_pull]
    rfl
  rw [he,LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_mono (LinearMap.range_comp_le_range f T)).trans (h (l.comp g)))

theorem rankAtMost.restricts (h : rankAtMost A b) (hr : Restricts A B) :
    rankAtMost B b := by
  intro l
  let F := (memberLinear m l).comp (compressLinear m p)
  have he (P : Projection m p) : F (law P) = member (tensor P) l := by
    unfold F
    rw [LinearMap.comp_apply,compress_law]
    rfl
  rw [← he]
  apply closed_rank_bound F hr
  rintro _ ⟨f,g,rfl⟩
  rw [he]
  exact h.pull f g l

end FiniteHilbert.Segre.Kronecker
