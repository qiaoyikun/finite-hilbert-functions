import FiniteHilbert.StringNormal
import FiniteHilbert.Realization

/-!
# F4 with no final ones

The isomorphism invariant is the maximum possible order of the square
of a primitive element, truncated at a+1. A simple arc realizes every
decrease in the order on classes.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.Binary.Short

open TwoStrings

variable {a k l : ℕ}
abbrev H (a : ℕ) := hilbert a 0

theorem valid (a : ℕ) (hk : 2 ≤ k) : Valid a a (single k) :=
  valid_single (by omega) (by omega) hk

variable (B : Frame a a (radicalDim (H a)))

theorem member (hk : 2 ≤ k) : law B (single k) ∈ X (H a) :=
  mem _ B (valid _ hk) (.inl ⟨rfl,rfl⟩)

theorem down (hk : 2 ≤ k) (hl : k ≤ l) :
    Degenerates (law B (single k)) (law B (single l)) :=
  single_down B (by omega) (by omega) (.inl ⟨rfl,rfl⟩) hk hl

theorem distinct (hk : 2 ≤ k) (hl : k < l) (hu : l ≤ a+1) :
    law B (single k) ∉ lawOrbit (law B (single l)) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ (member B hk)
  obtain ⟨x,y,w⟩ := of_models B (valid _ hk) hm
  obtain ⟨g,_,_,he⟩ := (single_iff hk).mp w
  intro ho
  obtain ⟨u,v,w'⟩ := (orbit_iff B ha (valid _ (hk.trans hl.le)) hm).mp ho
  obtain ⟨g',_,_,he'⟩ := (single_iff (hk.trans hl.le)).mp w'
  apply order_obstruction g hk he (fun i _ hi ↦ rank_two ha (by omega))
    g'.right (primitive g' (rank_two ha (by omega : 0 < a)))
  rw [he']
  exact Ideal.pow_le_pow_right hl (Ideal.pow_mem_pow g'.left _)

def index (r : Fin a) := r.rev.val + 2

theorem bounds (r : Fin a) : 2 ≤ index r ∧ index r ≤ a+1 := by unfold index; omega

theorem criterion (r p : Fin a) :
    Degenerates (law B (single (index r))) (law B (single (index p))) ↔ p ≤ r := by
  have ho : p ≤ r ↔ index r ≤ index p := by
    rw [← Fin.rev_le_rev]
    unfold index
    omega
  rw [ho]
  refine ⟨fun hd ↦ le_of_not_gt fun h ↦ ?_, down B (bounds r).1⟩
  exact distinct B (bounds p).1 h (bounds r).2
    (hd.antisymm (down B (bounds p).1 h.le))

theorem exhaustive (ha : 2 ≤ a) (β : Locus (H a)) :
    ∃ r : Fin a, β.val ∈ lawOrbit (law B (single (index r))) := by
  obtain ⟨A,hA,hm⟩ := (lawRealization _).2.1 _ β.property
  obtain ⟨x,y,k,g,hk,hu,he⟩ := TwoStrings.form hA ha
  let r : Fin a := (⟨k-2, by omega⟩ : Fin a).rev
  have hr : index r = k := by simp [index, r, Nat.sub_add_cancel hk]
  refine ⟨r,?_⟩
  rw [hr]
  obtain ⟨hx,hy⟩ := g.vanish (cutoff hA)
  exact (orbit_iff B hA (valid _ hk) hm).mpr ⟨x,y,(single_iff hk).mpr ⟨g,hx,hy,he⟩⟩

def diagram (ha : 2 ≤ a) : Fin a ≃o Classes (H a) :=
  let B := (frame a a (a := a) (s := 0) rfl).some
  labelIso (fun r ↦ ⟨law B (single (index r)), member B (bounds r).1⟩)
    (exhaustive B ha) (criterion B)

end FiniteHilbert.Binary.Short
