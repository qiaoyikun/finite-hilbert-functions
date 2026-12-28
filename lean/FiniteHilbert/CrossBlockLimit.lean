import FiniteHilbert.CrossBlockCompression
import FiniteHilbert.ResidualSpecialization

/-! There is no regularity assumption on the complementary block. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}
variable {t : Vec k} {d : ℂ}
variable {α β : Vec m →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec m)} {w : Vec m →ₗ[ℂ] Vec r}

theorem cross_cut (ha : SymSq.Fixed.Has A L) (hL : Thin L) (hn : n = r + 2*k + 1)
    (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (hb : CrossBlock B t d α β γ)
    (D : Projection r 2) (w : Vec m →ₗ[ℂ] Vec r) : Cut A (B + pull D w LinearMap.id) := by
  refine cut_residual B w (rootsOf L) (fun H h ↦ ?_) D
  obtain ⟨M,hM⟩ := Segre.record (op h.1)
  have hH : SymSq.Fixed.Has H M := ⟨h.1,hM⟩
  exact cross_separated ha hL hn ht hd hb hH ((regularAway_iff hH _).mp h) w

theorem split_cut (ha : SymSq.Fixed.Has A L) (hL : Thin L) (hn : n = r + 2*k + 1)
    (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (h : ∀ x y, tensor B x y = cross t d (β x) (α y) (γ y) +
      cross t d (β y) (α x) (γ x) + tensor D (w x) (w y)) : Cut A B := by
  let C := B - pull D w LinearMap.id
  have hc : CrossBlock C t d α β γ := by
    intro x y
    change tensor B x y - tensor (pull D w LinearMap.id) x y = _
    rw [tensor_pull,LinearMap.id_apply,h,add_sub_cancel_right]
  simpa only [C,sub_add_cancel] using cross_cut ha hL hn ht hd hc D w

end FiniteHilbert.Segre.Compression
