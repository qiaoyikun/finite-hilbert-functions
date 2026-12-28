import FiniteHilbert.ThreeRootSource

/-! Classify the maximal elements of the whole algebra order. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m q : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem two_of_max (hx : Represents L x) (hm : IsMax x) : 2 ≤ (rootsOf L).card := by
  have hp := Finset.card_pos.mpr (roots_nonempty hx)
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  by_contra! hc
  have ht := one_weight hx (by omega)
  have he := hm ((pair_le (by decide : 0 < 1) hn hx).mpr ht)
  have hu := support_le hx (pair_rep _ _) he
  rw [pair_card] at hu
  omega

theorem maximal_record (hx : Represents L x) :
    IsMax x ↔ Thin L ∧ min 3 n ≤ (rootsOf L).card := by
  constructor
  · intro h
    refine ⟨thin_of_max hx h,?_⟩
    have hp := two_of_max hx h
    by_contra! he
    obtain ⟨y,_,_,_,_,hlt⟩ := above_small (by omega) hx (by omega)
    exact hlt.not_ge (h hlt.le)
  rintro ⟨ht,hc⟩
  rcases min_le_iff.mp hc with h|h
  · exact max_of_three hx ht h
  intro y he
  obtain ⟨M,hy⟩ := (Segre.regular_iff y).mp fun hy ↦ hx.regular (SingularPencil.lower n he hy)
  have hu := (roots_card hy.properties.1.1).trans hy.properties.2.le
  exact (equal_support hx ht hy he (le_antisymm (hu.trans h) (support_le hy hx he))).ge

theorem maximal_iff (hn : 2 ≤ n) :
    IsMax x ↔ ∃ L, Represents L x ∧ Thin L ∧ min 3 n ≤ (rootsOf L).card := by
  constructor
  · intro h
    have hs : x ∉ SingularPencil.locus n := by
      intro hs
      have he := singular_below (pair_rep (by decide : 0 < 1) hn) (pair_thin ..) hs
      exact he.not_ge (h he.le)
    obtain ⟨L,hx⟩ := (Segre.regular_iff x).mp hs
    exact ⟨L,hx,(maximal_record hx).mp h⟩
  rintro ⟨L,hx,he⟩
  exact (maximal_record hx).mpr he

end FiniteHilbert.Segre.Compression
