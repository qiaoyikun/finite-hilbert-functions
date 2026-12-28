import FiniteHilbert.SimpleResidualObstruction
import FiniteHilbert.NonsimpleIndexRelation

/-! A sharp criterion for raising one index in a more general class. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {x y : Classes [1,n,2]}
variable {s : ℕ} {R : Projection s 2} {M P : List ℕ} {u : Classes [1,s,2]}

theorem raised_rank (hx : x ∈ indexSet n (P ++ [k+1]) r)
    (hy : y ∈ indexSet n (P ++ [k]) s) : normalRank x = normalRank y := by
  obtain ⟨_,ha⟩ := hx
  obtain ⟨_,hb⟩ := hy
  have he := ha.normal.trans hb.normal.symm
  simp only [List.length_append,List.length_singleton] at he
  exact Nat.add_right_cancel he

theorem raise_iff (hy : Extends (P ++ [k]) u y) (hd : s = r+2) :
    (∃ x ∈ indexSet n (P ++ [k+1]) r, y < x) ↔ u ∉ Determinants.stratum s s := by
  refine ⟨?_,hy.raise hd⟩
  rintro ⟨x,hx,hxy⟩ hs
  have hn := raised_rank hx (show y ∈ indexSet n (P ++ [k]) s from
    by obtain ⟨R,_,hr⟩ := hy; exact ⟨R,hr⟩)
  obtain ⟨H,h⟩ := hx
  have := (no_growth_simple h hy hs hn hxy.le).1
  omega

theorem tiny_raise_iff (hx : x ∈ indexSet n (P ++ [k+1]) r) (hy : Extends (P ++ [k]) u y)
    (hd : s = r+2) (hr : r ≤ 1) :
    y < x ↔ u ∉ Determinants.stratum s s :=
  ⟨fun he ↦ (raise_iff hy hd).mp ⟨x,hx,he⟩,nonsimple_below hx hy hd hr⟩

end FiniteHilbert.Segre.Kronecker
