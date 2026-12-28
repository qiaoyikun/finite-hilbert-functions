import FiniteHilbert.MinimalIndexList

/-! Classify the singular lists with at most one unit of excess over the minimum. -/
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
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}

theorem Presents.reorder (h : Presents L H x) (e : L.Perm M) : Presents M H x := by
  have hc : blockSize L = blockSize M := by rw [cost_eq,cost_eq,e.length_eq,e.sum_eq]
  have ho : (∃ k ∈ M, 0 < k) ∨ Function.Surjective H := by
    rcases h.output with ⟨k,hk,hp⟩ | hs
    · exact .inl ⟨k,e.mem_iff.mp hk,hp⟩
    exact .inr hs
  obtain ⟨y,hy⟩ := (presents_iff (n := n) (L := M) (H := H)).mpr
    ⟨h.size.trans (congrArg (r+·) hc),h.regular,ho⟩
  exact (h.eq hy e (.refl _)).symm ▸ hy

theorem short_zero (h : L.Perm (shortIndices z a)) :
    (0 :: L).Perm (shortIndices (z+1) a) := by
  simpa only [shortIndices,List.replicate_succ,List.cons_append] using h.cons 0

theorem short_one (h : L.Perm (shortIndices z a)) :
    (1 :: L).Perm (shortIndices z (a+1)) := by
  rw [shortIndices,List.replicate_succ]
  exact List.perm_cons_append_cons 1 h

theorem near_minimal (h : L.sum + L.count 0 ≤ L.length + 1) :
    ∃ z a, L.Perm (shortIndices z a) ∨ L.Perm (2 :: shortIndices z a) := by
  induction L with
  | nil => exact ⟨0,0,.inl (.refl _)⟩
  | cons k L ih =>
    have ht : L.length ≤ L.sum + L.count 0 := by
      have := (cost_lower L).1
      rw [cost_eq] at this
      omega
    simp only [List.sum_cons,List.count_cons,List.length_cons] at h
    have hk' : 1 ≤ k + (if k == 0 then 1 else 0) := by
      cases k with
      | zero => decide
      | succ k => exact Nat.le_add_right_of_le (Nat.succ_pos _)
    obtain ⟨z,a,hp|hp⟩ := ih (by omega)
    · match k with
      | 0 => exact ⟨z+1,a,.inl (short_zero hp)⟩
      | 1 => exact ⟨z,a+1,.inl (short_one hp)⟩
      | k+2 =>
        have he : k = 0 := by omega
        subst k
        exact ⟨z,a,.inr (hp.cons 2)⟩
    have hs := hp.sum_eq
    have hz := hp.count_eq 0
    have hl := hp.length_eq
    simp [short_length,short_count,shortIndices,List.sum_replicate,List.count_replicate] at hs hz hl
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · exact ⟨z+1,a,.inr ((hp.cons 0).trans ((List.Perm.swap _ _ _).trans
        ((short_zero (.refl _)).cons 2)))⟩
    exact ⟨z,a+1,.inr ((hp.cons 1).trans ((List.Perm.swap _ _ _).trans
      ((short_one (.refl _)).cons 2)))⟩

end FiniteHilbert.Segre.Kronecker
