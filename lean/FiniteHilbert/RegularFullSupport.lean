import FiniteHilbert.RegularTopDimension
import FiniteHilbert.DistinctDiagonal

/-! Full support forces a simple record and the first lower support permits repeated simple blocks. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

theorem simple_record (hx : Represents L x) (hs : (rootsOf L).card = n) :
    ∃ u : Vec n, Function.Injective u ∧ Represents (Four.singles u) x := by
  obtain ⟨u,hu⟩ := hx.roots
  have hi : Function.Injective u := by
    apply Diagonal.injective_of_card
    rw [root_support (Diagonal.record u).pos (roots_singles u),
      ← root_support hx.properties.1.1 hu,hs]
  have hp := reduced_perm hi hx.properties.1.1 ((roots_transfer hu).mp (roots_singles u))
  exact ⟨u,hi,Deformation.perm_rep hx hp.symm⟩

theorem simple_iff :
    x ∈ stratum n n ↔ ∃ u : Vec n, Function.Injective u ∧ Represents (Four.singles u) x := by
  refine ⟨fun ⟨_,hx,hs⟩ ↦ simple_record hx hs,?_⟩
  rintro ⟨u,hi,hx⟩
  exact ⟨_,hx,Diagonal.support_card hi⟩

theorem maximal_simple (hx : Represents L x) (hs : (rootsOf L).card = n) :
    IsMax x := by
  obtain ⟨u,hi,hu⟩ := simple_record hx hs
  exact Compression.simple_maximal hi hu

theorem short_of_noncyclic (hx : Represents L x) (ht : ¬ Thin L) :
    (rootsOf L).card ≤ n-1 := by
  have hn : (rootsOf L).card ≠ n :=
    fun he ↦ ht ((Compression.maximal_record hx).mp (maximal_simple hx he)).1
  have hh := (support_range hx).2
  omega

theorem realize_noncyclic (hs : 2 ≤ s) (hl : s < n) :
    ∃ L, (∃ x : Classes [1,n,2], Represents L x) ∧ ¬ Thin L ∧ (rootsOf L).card = s := by
  let u := residues n s
  have he : (rootsOf (Four.singles u)).card = s := by
    rw [root_support (Diagonal.record u).pos (roots_singles u),residues_support (by omega) hl.le,
      grid_card]
  refine ⟨_,(admissible_iff (Diagonal.size_singles u)).mp
    (admissible_of_two (Diagonal.record u).pos (by omega)),?_,he⟩
  intro ht
  have hi : Function.Injective u := by
    rw [Thin,Four.singles,List.map_ofFn,List.nodup_ofFn] at ht
    exact ht
  exact hl.ne (he.symm.trans (Diagonal.support_card hi))

end FiniteHilbert.Segre.Determinants
