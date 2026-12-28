import FiniteHilbert.LiftResidualPlane
import FiniteHilbert.CommonListLimit
import FiniteHilbert.ExtensionLimits
import FiniteHilbert.FixedLimitClasses

/-! Test a change of singular indices entirely on the regular residuals. -/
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

theorem balanced_transfer (ha : Compression.Decomposition A L H)
    (hz : Compression.Decomposition Z M R) (hl : BalancedAt L k)
    (hd : m + L.sum = s + M.sum) {b : Vec m →ₗ[ℂ] Vec s} (hb : Function.Injective b)
    (hc : Cut H (pull R b LinearMap.id)) : SymSq.Fixed.Limit A Z := by
  obtain ⟨p,a,hp,hi,ht⟩ := lift_plane hz hb
  exact balanced_cut ha hl (by omega) hi (hc.trans ht)

theorem Presents.transfer (hx : Presents (P ++ L) H x) (hy : Presents (P ++ M) R y)
    (hl : BalancedAt L k) (hd : m + L.sum = s + M.sum)
    {b : Vec m →ₗ[ℂ] Vec s} (hb : Function.Injective b)
    (hc : Cut H (pull R b LinearMap.id)) : y ≤ x := by
  obtain ⟨A,ha⟩ := realize_list hx.regular hx.size
  obtain ⟨Z,hz⟩ := realize_list hy.regular hy.size
  refine SymSq.Fixed.Limit.le (append_limit ha hz ?_) (hx.in_orbit ha) (hy.in_orbit hz)
  exact fun h g ↦ balanced_transfer h g hl hd hb hc

end FiniteHilbert.Segre.Kronecker
