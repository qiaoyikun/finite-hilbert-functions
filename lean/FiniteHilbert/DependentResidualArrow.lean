import FiniteHilbert.ExtensionHasse
import FiniteHilbert.LeastRegularClass

/-! Determine the unique incoming arrow within a fixed list to its dependent residual. -/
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
variable {u : Classes [1,r,2]}
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

theorem between_indices {z : Classes [1,n,2]} (hx : x ∈ indexSet n L r)
    (hy : y ∈ indexSet n L r) (h : y ≤ z) (g : z ≤ x) : z ∈ indexSet n L r :=
  (Moduli.locallyClosed_convex (index_locallyClosed n L r)).out hy hx ⟨h,g⟩

theorem extends_mem (hx : Extends L u x) : x ∈ indexSet n L r := by
  obtain ⟨H,_,h⟩ := hx
  exact ⟨H,h⟩

theorem extends_above_dependent (hx : x ∈ indexSet n L r) (hy : y ∈ dependentSet n L r)
    (hn : y ≠ x) : ∃ u : Classes [1,r,2], Extends L u x := by
  rw [index_union] at hx
  rcases hx with ⟨u,_,h⟩|hx
  · exact ⟨u,h⟩
  exact (hn (dependent_unique n L r hy hx)).elim

theorem dependent_arrow (h : Extends L u x) (hy : y ∈ dependentSet n L r) (hr : 2 ≤ r) :
    Arrow x y ↔ u = leastRegular hr := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := extends_iff.mpr ⟨h.size,(least_regular hr).1⟩
    have hl := (h.le_iff hz).mpr ((least_regular hr).2 h.regular)
    have heq := hl.eq_or_lt.resolve_right (he.2 (dependent_lt hz hy))
    exact ((h.eq_iff hz).mp heq.symm).2
  rintro rfl
  refine ⟨dependent_lt h hy,fun z h₁ h₂ ↦ ?_⟩
  have hm : y ∈ indexSet n L r := by rw [index_union]; exact .inr hy
  obtain ⟨v,hv⟩ := extends_above_dependent (between_indices (extends_mem h) hm h₁.le h₂.le)
    hy h₁.ne
  exact h₂.not_ge ((hv.le_iff h).mpr ((least_regular hr).2 hv.regular))

end FiniteHilbert.Segre.Kronecker
