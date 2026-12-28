import FiniteHilbert.SegreFamilyDimension

/-! Construct a cyclic pencil for each possible number of distinct roots. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

def residues (n s : ℕ) : Vec n := fun i ↦ ((i.val % s : ℕ) : ℂ)

theorem residues_support (hs : 0 < s) (hl : s ≤ n) :
    BinaryForms.support (residues n s) = grid s := by
  ext t
  rw [BinaryForms.mem_support,grid,Finset.mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,Nat.mod_lt i.val hs⟩,Finset.mem_univ _,rfl⟩
  rintro ⟨i,_,rfl⟩
  exact ⟨Fin.castLE hl i,by simp [residues,Nat.mod_eq_of_lt i.isLt]⟩

theorem support_range (hx : Represents L x) :
    1 ≤ (rootsOf L).card ∧ (rootsOf L).card ≤ n :=
  ⟨Finset.card_pos.mpr (roots_nonempty hx),
    (roots_card hx.properties.1.1).trans hx.properties.2.le⟩

theorem realize_support (hn : 2 ≤ n) (hs : 0 < s) (hl : s ≤ n) :
    ∃ L, (∃ x : Classes [1,n,2], Represents L x) ∧ Thin L ∧ (rootsOf L).card = s := by
  obtain ⟨x,hx⟩ := packed_tuple hn (residues n s)
  have h := (roots_transfer (M := pack (Four.singles (residues n s)))
    (roots_singles (residues n s))).mpr (funext (pack_total _))
  exact ⟨_,⟨x,hx⟩,thin_row ..,by
    rw [root_support hx.properties.1.1 h,residues_support hs hl,grid_card]⟩

end FiniteHilbert.Segre.Determinants
