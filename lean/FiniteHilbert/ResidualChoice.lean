import FiniteHilbert.IndexLocusDimension

/-! Use arbitrary coordinates on a regular residual, and isolate the very small case. -/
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

theorem Extends.present (h : Extends M u y) (hr : law R ∈ orbit u) : Presents M R y := by
  obtain ⟨z,hz⟩ := (presents_iff (n := n) (L := M) (H := R)).mpr
    ⟨h.size,mt (SingularPencil.in_locus hr).mpr h.regular,.inr (surj_of_orbit hr)⟩
  have he : y = z := (h.eq_iff (show Extends M u z from ⟨_,hr,hz⟩)).mpr ⟨.refl _,rfl⟩
  exact he.symm ▸ hz

theorem tiny_dependent (hx : x ∈ indexSet n L r) (hr : r ≤ 1) : x ∈ dependentSet n L r := by
  obtain ⟨D,h⟩ := hx
  refine ⟨D,h,fun hs ↦ ?_⟩
  obtain ⟨a,ha⟩ := h.extends_iff.mpr hs
  exact (Nat.not_le_of_lt (Nat.lt_succ_of_le hr)) (regular_size ha.regular)

theorem tiny_unique (n : ℕ) (L : List ℕ) (hr : r ≤ 1) :
    (indexSet n L r).Subsingleton :=
  fun _ hx _ hy ↦ dependent_unique n L r (tiny_dependent hx hr) (tiny_dependent hy hr)

end FiniteHilbert.Segre.Kronecker
