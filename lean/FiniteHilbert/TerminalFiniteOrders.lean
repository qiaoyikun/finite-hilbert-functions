import FiniteHilbert.TerminalDeficit
import FiniteHilbert.TerminalArithmeticCases
import FiniteHilbert.Full
import FiniteHilbert.StretchedOrder
import FiniteHilbert.PencilOutputs
import FiniteHilbert.CubicDiagram

/-!
# Finite terminal orders without the general list

Use the smaller last entry m. For m = 0 there is just one point.
In degree two a single output gives the rank chain and two outputs
give the ternary pencil. The sole higher case is a binary cubic.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Terminal

variable {n d q r : ℕ}

theorem quadratic_profile (n q : ℕ) : profile n 2 q = [1,n,q] := by
  simp [profile,lower,show List.range 2 = [0,1] by decide,monomialCount]

def finiteDiagram (n d m : ℕ) : Diagram :=
  if m = 0 then .of (Fin 1)
  else if d ≠ 2 then .of (Fin 3)
  else if m = 1 then .of (Fin n)
  else .of Fixed.pencils.Vertex

theorem sorted_order (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n d) (hp : q*r < n^2) :
    Nonempty ((finiteDiagram n d q).V ≃o Classes (profile n d q)) := by
  have ht := two_letters hn hq (hq.trans_le ho) hs
  rcases hd.eq_or_lt with h|h
  · subst d
    rcases small_quadratic ht hq ho hs hp.le with
      rfl|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rw [quadratic_profile]
      exact ⟨Stretch.diagram (s := 1) (n := n) hn le_rfl⟩
    · exact ⟨Pencils.outputDiagram⟩
    · omega
    omega
  rcases small_higher ht h hq ho hs hp.le with
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨ScalarTail.Three.diagram 0⟩
  all_goals omega

theorem finite_order (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : q+r = monomialCount n d) (hp : q*r < n^2) :
    Nonempty ((finiteDiagram n d (min q r)).V ≃o Classes (profile n d q)) := by
  by_cases h : r = 0
  · subst r
    rw [Nat.add_zero] at hs
    rw [min_eq_right (Nat.zero_le _),hs]
    exact ⟨singletonDiagram (full_card_of_test (full hn hd))⟩
  rcases le_total q r with ho|ho
  · rw [min_eq_left ho]
    exact sorted_order hn hd hq ho hs hp
  rw [min_eq_right ho]
  have hr := Nat.pos_of_ne_zero h
  obtain ⟨e⟩ := sorted_order hn hd hr ho ((Nat.add_comm r q).trans hs)
    ((Nat.mul_comm r q).trans_lt hp)
  exact ⟨e.trans (paired hn hd hq hr hs).orderIso.symm⟩

def finiteNumbers (n d m : ℕ) : ℕ × ℕ :=
  if m = 0 then (1,0)
  else if d ≠ 2 then (3,2)
  else if m = 1 then (n,n-1)
  else (8,9)

theorem diagram_numbers {m : ℕ} :
    (Nat.card (finiteDiagram n d m).V,coverCount (finiteDiagram n d m).V) =
      finiteNumbers n d m := by
  change (fun D : Diagram ↦ (Nat.card D.V,coverCount D.V)) (finiteDiagram n d m) = _
  unfold finiteDiagram finiteNumbers
  split
  · exact Prod.ext (Nat.card_fin 1) (chain_coverCount 1)
  split
  · exact Prod.ext (Nat.card_fin 3) (chain_coverCount 3)
  split
  · exact Prod.ext (Nat.card_fin n) (chain_coverCount n)
  exact Prod.ext Fixed.pencils.vertices Fixed.pencils_covers

namespace Shape

variable {H : HF} (h : Shape H r)
include h

theorem order_iff :
    Nonempty ((finiteDiagram (embDim H) (lastDegree H) (min (lastSize H) r)).V ≃o
      Classes H) ↔ r * lastSize H < embDim H ^ 2 := by
  constructor
  · rintro ⟨e⟩
    exact h.finite_necessary (Finite.of_equiv _ e.toEquiv)
  intro hp
  have e := finite_order h.letters_pos h.degree h.positive_last h.slots
    ((Nat.mul_comm _ _).trans_lt hp)
  rwa [← h.profile_eq] at e

theorem finite_iff : Finite (Classes H) ↔ r * lastSize H < embDim H ^ 2 := by
  refine ⟨h.finite_necessary, fun hp ↦ ?_⟩
  obtain ⟨e⟩ := h.order_iff.mpr hp
  exact Finite.of_equiv _ e.toEquiv

theorem zero_iff : ModalityExactly H 0 ↔ r * lastSize H < embDim H ^ 2 := by
  rw [← h.finite_iff, classes_finite_iff, finitelyManyClasses_iff_not_one]
  exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨modalityAtLeast_mono (Nat.zero_le _) h.deficit, hm⟩⟩

theorem counts (hp : r * lastSize H < embDim H ^ 2) :
    (Nat.card (Classes H),coverCount (Classes H)) =
      finiteNumbers (embDim H) (lastDegree H) (min (lastSize H) r) := by
  obtain ⟨e⟩ := h.order_iff.mpr hp
  rw [Nat.card_congr e.symm.toEquiv,coverCount_congr e.symm]
  exact diagram_numbers

end Shape

end FiniteHilbert.Terminal
