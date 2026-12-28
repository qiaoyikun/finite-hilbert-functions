import FiniteHilbert.ResidualTransfer
import FiniteHilbert.NearMinimalIndices

/-! Compare two sublists of the same sum, with optional degeneration of the residual. -/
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
variable {H' : Projection r 2}
variable {P : List ℕ}

theorem Presents.balance (hx : Presents (P ++ L) H x) (hy : Presents (P ++ M) H' y)
    (hl : BalancedAt L k) (hd : L.sum = M.sum)
    (hc : SymSq.Fixed.Limit H H') : y ≤ x :=
  hx.transfer hy hl (congrArg (r+·) hd) (b := LinearMap.id) Function.injective_id
    (by rw [pull_id,cut_iff]; exact hc)

theorem balance_pair {i j : ℕ}
    (hx : Presents ((i+j)/2 :: (i+j+1)/2 :: P) H x) (hy : Presents (i :: j :: P) H y) :
    y ≤ x := by
  have e (a b) : List.Perm (a :: b :: P) (P ++ [a,b]) :=
    List.perm_append_comm (l₁ := [a,b]) (l₂ := P)
  refine (hx.reorder (e _ _)).balance (hy.reorder (e _ _)) (k := (i+j)/2) ?_ ?_ (.refl H)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  simp only [List.sum_cons,List.sum_nil]
  omega

end FiniteHilbert.Segre.Kronecker
