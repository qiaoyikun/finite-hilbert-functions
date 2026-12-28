import FiniteHilbert.Classes
import HilbertModality.Full

/-! The singleton diagrams for the field and for every full truncation (F1). -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

/-- A one-point order is canonically isomorphic to the one-vertex diagram. -/
def singletonDiagram {H : HF} (h : Nat.card (Classes H) = 1) : Fin 1 ≃o Classes H := by
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.mp h
  letI : Unique (Classes H) := ⟨⟨hn.some⟩, fun _ ↦ hs.elim _ _⟩
  exact OrderIso.ofUnique _ _

theorem field_card : Nat.card (Classes [1]) = 1 := by
  obtain ⟨A, ha⟩ := field_realizable_finite.1
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ rep_injective _ (Subtype.ext ?_)⟩,
    ⟨Quotient.mk (algebraIsomorphism _) ⟨A, ha⟩⟩⟩
  apply lawCoordinates_injective
  funext i
  exact (Fin.elim0 i.1)

def fieldDiagram : Fin 1 ≃o Classes [1] := singletonDiagram field_card

theorem full_card_of_test {H : HF} (h : f1 H = true) : Nat.card (Classes H) = 1 := by
  obtain ⟨A, ha⟩ := (f1_admissible h).realizable
  refine Nat.card_eq_one_iff_unique.mpr
    ⟨⟨?_⟩, ⟨Quotient.mk (algebraIsomorphism H) ⟨A, ha⟩⟩⟩
  intro a b
  obtain ⟨f⟩ := a.out.property.truncEquiv_of_f1 h
  obtain ⟨g⟩ := b.out.property.truncEquiv_of_f1 h
  have he : Quotient.mk (algebraIsomorphism H) a.out = Quotient.mk _ b.out :=
    Quotient.sound (show Isomorphic a.out.val b.out.val from ⟨f.symm.trans g⟩)
  rwa [Quotient.out_eq, Quotient.out_eq] at he

theorem full_test {n e : ℕ} (hn : 0 < n) (he : 0 < e) : f1 (fullSequence n e) = true := by
  have hc (i : ℕ) (hi : i < e) :
      coeff (fullSequence n e) (i+1) = Nat.choose (n+i) (i+1) := by
    have hl : i + 1 < (fullSequence n e).length := by simp [fullSequence, hi]
    rw [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    simp [fullSequence]
  have hd : embDim (fullSequence n e) = n := by simpa [embDim] using hc 0 he
  have hl : lastDegree (fullSequence n e) = e := by simp [lastDegree, fullSequence]
  simp only [f1, hd, hl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨hn, he⟩, rfl⟩, hc⟩

theorem full_card {n e : ℕ} (hn : 0 < n) (he : 0 < e) :
    Nat.card (Classes (fullSequence n e)) = 1 :=
  full_card_of_test (full_test hn he)

def fullDiagram {n e : ℕ} (hn : 0 < n) (he : 0 < e) :
    Fin 1 ≃o Classes (fullSequence n e) :=
  singletonDiagram (full_card hn he)

end FiniteHilbert
