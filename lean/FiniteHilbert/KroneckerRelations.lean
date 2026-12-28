import FiniteHilbert.FirstDependencyTest

/-! Spaces of simultaneous relations among the rows of an ordered pair. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

def relations (F : PairMap U) (j : ℕ) : Submodule ℂ (Fin j → U) where
  carrier := {x | (∀ i, member F (atSlope (nodes j i)) (x i) = 0) ∧
    member F first (∑ i, x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp only [Set.mem_setOf_eq,Pi.add_apply,map_add,Finset.sum_add_distrib,hx,hy,
      hx',hy',add_zero,and_self,implies_true]
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    simp only [Set.mem_setOf_eq,Pi.smul_apply,map_smul,← Finset.smul_sum,hx,hx',
      smul_zero,and_self,implies_true]

theorem mem_relations {x : Fin j → U} :
    x ∈ relations F j ↔ (∀ i, member F (atSlope (nodes j i)) (x i) = 0) ∧
      member F first (∑ i, x i) = 0 := Iff.rfl

def defect (F : PairMap U) (j : ℕ) := finrank ℂ (relations F j)

theorem defect_zero : defect (tensor A) j = 0 ↔ FreeRows A (nodes j) := by
  rw [defect,Submodule.finrank_eq_zero,eq_bot_iff]
  constructor
  · exact fun h x hx hr i ↦ congrFun (show x = 0 from h (show x ∈ relations (tensor A) j
      from ⟨hx,hr⟩)) i
  intro h x hx
  exact funext (h x hx.1 hx.2)

theorem regular_defect (h : ¬ SingularPencil.Singular A) (j : ℕ) :
    defect (tensor A) j = 0 := defect_zero.mpr (free_iff.mpr h j)

theorem last_defect :
    defect (tensor A) (n+1) = 0 ↔ ¬ SingularPencil.Singular A :=
  ⟨fun he hs ↦ failure_bound hs (defect_zero.mp he),fun h ↦ regular_defect h _⟩

end FiniteHilbert.Segre.Kronecker
