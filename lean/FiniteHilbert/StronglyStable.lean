import FiniteHilbert.ShearIncrease

/-!
# Strongly stable monomial specializations

Among the generating systems below the prescribed class maximize a
bounded integer. The corresponding monomial degeneration has a shifted
set of standard monomials, hence a strongly stable defining ideal.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial

variable {H : HF}

def scores (a : Classes H) : Set ℕ :=
  {k | ∃ b : Locus H, ofLaw b ≤ a ∧
    ∃ B : Alphabet (embDim H) (lastDegree H) b.val, B.total = k}

theorem scores_nonempty (a : Classes H) : (scores a).Nonempty := by
  obtain ⟨A⟩ := minimal_alphabet a
  exact ⟨_,rep a,(ofLaw_rep a).le,A,rfl⟩

theorem scores_bdd (a : Classes H) : BddAbove (scores a) := by
  refine ⟨(lastDegree H + 2)^(embDim H) * (lastDegree H + 1) * radicalDim H,?_⟩
  rintro k ⟨_,_,B,rfl⟩
  exact B.total_bound

theorem shifted_below (a : Classes H) :
    ∃ b : Locus H, ofLaw b ≤ a ∧
      ∃ T : Table (embDim H) (lastDegree H) b.val, Shifted T.diagram := by
  obtain ⟨c,hc,B,hB⟩ := Nat.sSup_mem (scores_nonempty a) (scores_bdd a)
  let b : Locus H := ⟨B.limit,B.limit_mem c.property⟩
  have hb : ofLaw b ≤ a := ((ofLaw_le_iff c b).mpr B.specializes).trans hc
  refine ⟨b,hb,B.table,?_⟩
  intro i j h w hw
  by_contra hn
  obtain ⟨R,_,hm⟩ := (lawRealization H).2.1 b.val b.property
  have ht := B.total_lt hm h hw hn
  apply ht.not_ge
  rw [hB]
  exact le_csSup (scores_bdd a) ⟨b,hb,B.table.changed hm h,rfl⟩

theorem shifted_specialization (a : Classes H) :
    ∃ (b : Classes H) (D : Finset (Word (embDim H))), b ≤ a ∧ Diagram H D ∧ Shifted D ∧
      Nonempty ((Poly (embDim H) ⧸ ideal D) ≃ₐ[ℂ] b.out.val.carrier) := by
  obtain ⟨b,hb,T,hs⟩ := shifted_below a
  exact ⟨_,_,hb,T.isDiagram b.property,hs,quotient_of_locus b T rfl⟩

theorem closed_quotient {a : Classes H} (ha : ClosedOrbit a) :
    ∃ D : Finset (Word (embDim H)), Diagram H D ∧ Shifted D ∧
      Nonempty ((Poly (embDim H) ⧸ ideal D) ≃ₐ[ℂ] a.out.val.carrier) := by
  obtain ⟨b,D,hb,h⟩ := shifted_specialization a
  have he := le_antisymm hb ((closedOrbit_iff a).mp ha hb)
  exact ⟨D,by rwa [he] at h⟩

/-- The standard set in the companion project's notation. -/
theorem companion_form {a : Classes H} (ha : ClosedOrbit a) :
    ∃ D : Finset (Word (embDim H)), StandardSet H (asNat D) ∧
      (∀ w ∈ asNat D, ∀ i ∈ w, i < embDim H) ∧ Shifted D ∧
      Nonempty ((Poly (embDim H) ⧸ ideal D) ≃ₐ[ℂ] a.out.val.carrier) := by
  obtain ⟨D,hD,h⟩ := closed_quotient ha
  exact ⟨_,hD.standardSet,asNat_bounded D,h⟩

abbrev ShiftedDiagrams (H : HF) :=
  {D : Finset (Word (embDim H)) // Diagram H D ∧ Shifted D}

abbrev Closed (H : HF) := {a : Classes H // ClosedOrbit a}

def closedDiagram (H : HF) (a : Closed H) : ShiftedDiagrams H :=
  ⟨(closed_quotient a.property).choose,(closed_quotient a.property).choose_spec.1,
   (closed_quotient a.property).choose_spec.2.1⟩

theorem closedDiagram_spec (H : HF) (a : Closed H) :
    Nonempty ((Poly (embDim H) ⧸ ideal (closedDiagram H a).val) ≃ₐ[ℂ] a.val.out.val.carrier) :=
  (closed_quotient a.property).choose_spec.2.2

theorem closedDiagram_injective (H : HF) : Function.Injective (closedDiagram H) := by
  intro a b he
  have ha := closedDiagram_spec H a
  rw [he] at ha
  have hiso : Isomorphic a.val.out.val b.val.out.val :=
    ⟨ha.some.symm.trans (closedDiagram_spec H b).some⟩
  have hq : Quotient.mk (algebraIsomorphism H) a.val.out =
      Quotient.mk (algebraIsomorphism H) b.val.out := Quotient.sound hiso
  exact Subtype.ext (by simpa only [Quotient.out_eq] using hq)

end FiniteHilbert.Monomial
