import FiniteHilbert.RegularDensity
import FiniteHilbert.SeparatedCompression

/-! A cyclic source fills every space of smaller ordered pencils by restriction. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}

theorem every_cut (hA : SymSq.Fixed.Has A L) (ht : Thin L) (hd : m < n)
    (B : Projection m 2) : Cut A B :=
  regularAway_induction (rootsOf L) (Cut A) (fun _ h ↦ cut_away hA ht h hd)
    (fun _ hf h ↦ cut_arc hf h 0) B

theorem cut_of_rank (hA : SymSq.Fixed.Has A L) (ht : Thin L)
    (hd : finrank ℂ (LinearMap.range (tensor B)) < n) : Cut A B := by
  obtain ⟨f,u,he⟩ := reduce_inputs B (n := finrank ℂ (LinearMap.range (tensor B))) le_rfl
  exact he ▸ (every_cut hA ht hd (pull B u LinearMap.id)).pull f

theorem inactive_limit (hA : SymSq.Fixed.Has A L) (ht : Thin L) {Y : Projection n 2}
    (h : ¬Function.Injective (tensor Y)) : SymSq.Fixed.Limit A Y := by
  refine cut_iff.mp (cut_of_rank hA ht ?_)
  have hk := (tensor Y).finrank_range_add_finrank_ker
  rw [show finrank ℂ (Vec n) = n by simp [Vec]] at hk
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero] at h
  omega

end FiniteHilbert.Segre.Compression
