import FiniteHilbert.RepeatedRootTransfer
import FiniteHilbert.ResidualChoice
import FiniteHilbert.RegularFullSupport

/-! Pass the repeated-root degeneration to residual algebra classes. -/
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
open Operator
open scoped Classical
variable {N : Blocks ℂ} {t : ℂ}
open Determinants
variable {u : Classes [1,s,2]}

theorem Extends.raise (hy : Extends (P ++ [k]) u y) (hd : s = r+2)
    (hc : u ∉ Determinants.stratum s s) : ∃ x ∈ indexSet n (P ++ [k+1]) r, y < x := by
  obtain ⟨N,hn⟩ := (Segre.regular_iff u).mp hy.regular
  have hh : (rootsOf N).card < s :=
    lt_of_le_of_ne (support_range hn).2 (fun e ↦ hc ⟨N,hn,e⟩)
  obtain ⟨R,h,hr,ht⟩ := hn
  exact raise_index (hy.present hr) hd h ht hh

theorem nonsimple_below (hx : x ∈ indexSet n (P ++ [k+1]) r) (hy : Extends (P ++ [k]) u y)
    (hd : s = r+2) (hr : r ≤ 1) (hc : u ∉ Determinants.stratum s s) : y < x := by
  obtain ⟨z,hz,he⟩ := hy.raise hd hc
  exact tiny_unique n _ hr hz hx ▸ he

end FiniteHilbert.Segre.Kronecker
