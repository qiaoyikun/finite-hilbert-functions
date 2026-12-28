import FiniteHilbert.UpperCollision

/-! Weak inequalities and equality of the total degree force exact root multiplicities. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.BinaryForms
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}
variable {rows : List (Blocks ℂ)} {f : ℂ → ℂ}
open Deformation
open SymSq.Minors
open scoped ENat

theorem joined_length (he : L.Perm rows.flatten) (f : ℂ → ℂ) (t : ℂ) :
    total (joined rows f) t = ∑ a ∈ cluster L f t, total L a := by
  have hp : (relabel rows.flatten f).Perm (relabel L f) := he.symm.map _
  rw [joined_total,show total (relabel rows.flatten f) t = total (relabel L f) t
    from (hp.map _).sum_eq]
  exact total_fiber f t (Finset.Subset.refl _)

theorem Ranked.multiplicity (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hs : size L = size M) (hd : Dominates (joined rows f) M) (t : ℂ) :
    ∑ a ∈ cluster L f t, total L a = total M t := by
  rw [← joined_length he]
  refine hd.totals (hr.joined_valid f) ?_ t
  rw [hr.joined_size,← hs]
  exact (he.symm.map Prod.snd).sum_eq

theorem Ranked.support (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hm : valid M) (hs : size L = size M) (hd : Dominates (joined rows f) M) :
    (rootsOf L).image f = rootsOf M := by
  have hl : valid L := fun z hz ↦ hr.valid_flat z (he.mem_iff.mp hz)
  ext t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    by_contra hn
    have hp := Finset.single_le_sum (f := total L) (fun _ _ ↦ Nat.zero_le _)
      (show a ∈ cluster L f (f a) from Finset.mem_filter.mpr ⟨ha,rfl⟩)
    rw [hr.multiplicity he hs hd,total_off hn] at hp
    exact (total_pos hl ha).not_ge hp
  intro ht
  by_contra hn
  have hz : cluster L f t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    exact hn (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mp ha⟩)
  have hp := total_pos hm ht
  rw [← hr.multiplicity he hs hd,hz,Finset.sum_empty] at hp
  exact hp.false

end FiniteHilbert.Segre.Collision
