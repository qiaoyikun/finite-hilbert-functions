import FiniteHilbert.KernelDimensionLift
import FiniteHilbert.KroneckerRowMatrix
import FiniteHilbert.SingularIndexFormula

/-! Choose polynomial solutions of every row test over a common index locus. -/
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
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}

theorem move_relations_at (h : Compression.Decomposition A L H) (j : ℕ) :
    ∃ Q : Law (n+2) → (Fin j → Vec n) → Fin j → Vec n,
      (∀ v (l : Dual ℂ (Fin j → Vec n)), PolyOn lawCoordinates (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ relations (tensor A) j, Q (law A) v = v) ∧
      ∀ {s} {R : Projection s 2} {Z : Projection n 2},
        Compression.Decomposition Z L R → ∀ v, Q (law Z) v ∈ relations (tensor Z) j := by
  let T := (rowMatrix n j).comp (compressLinear n 2)
  have he (Z : Projection n 2) : ker (T (law Z)) = relations (tensor Z) j := by
    rw [show T (law Z) = rowMatrix n j Z by rw [LinearMap.comp_apply,compress_law],row_kernel]
  obtain ⟨Q,hQ,h0,hq⟩ := move_kernel_bound (a := lawCoordinates) T
    (fun v l ↦ law_linear (l.comp ((LinearMap.applyₗ v).comp T))) (law A)
  rw [he] at h0 hq
  refine ⟨Q,hQ,h0,fun {s R Z} hz ↦ hq (law Z) _ (he Z).ge ?_⟩
  exact ((total_defect h j).trans (total_defect hz j).symm).le

end FiniteHilbert.Segre.Kronecker
