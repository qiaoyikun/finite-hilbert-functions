import FiniteHilbert.MarkedArithmetic
import FiniteHilbert.LongScalarSpectrum

/-! Exact parameter counts on the incoming families of the two terminal diagrams. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar FiniteHilbert.Parameters
open FiniteHilbert.Moduli FiniteHilbert.Presentation
variable {H : HF} {D : Diagram H d} (hD : Equivariant D) (k : Subfield ℂ)

include hD

theorem eligible_count {i : Fin d} (hi : Eligible n v i) :
    count k (D.map v) ≤ n-2 := by
  have he : n+2 < n+3 := by omega
  have ha : Above D he (chart he v i) (D.map v) := ⟨v,i,hi,rfl,rfl⟩
  rw [← count_mark k hD ha]
  exact (LongScalar.count_le (lower n) he k _).trans (by omega)

theorem source_upper (hj : Valid d j) {A : Classes H} (ha : Arrow A (D.twoPoint j)) :
    count k A ≤ d-j-2 := by
  obtain ⟨v,rfl⟩ := D.onto A
  obtain ⟨_,i,hi⟩ := (D.arrow_two hj v).mp ha
  unfold Valid at hj
  exact eligible_count hD k (n := d-j) (i := i) (by unfold Eligible; omega)

theorem source_lower (hj : Valid d j) (hm : n = d-j) (hn : 2 ≤ n)
    (hr : r ≤ n-2) (ha : Available k r) :
    ∃ A, Arrow A (D.twoPoint j) ∧ count k A = r := by
  have he : n+2 < n+3 := by omega
  have hd : n < d := by unfold Valid at hj; omega
  have hb : r ≤ sourceBound (n+2) n := by unfold sourceBound; omega
  obtain ⟨x,hx,hc⟩ := (LongScalar.source_spectrum (lower n) he k hn
    (by omega : 0 < n) le_rfl).mpr ⟨hb,ha⟩
  have hm0 := mono_ne (lower n) he (r := n) le_rfl
  let y : Punctured he := ⟨x,fun h ↦ hm0 (minimal (lower n) he (hx.le.trans_eq h))⟩
  let z : Punctured he := ⟨_,hm0⟩
  have hf : forget D he hd z = D.twoPoint j := by
    rw [forget_power D he hd (j := n) (by omega) le_rfl rfl]
    exact congrArg D.twoPoint (by unfold smaller; unfold Valid at hj; omega)
  refine ⟨forget D he hd y,?_,(count_mark k hD ((graph D he hd y _).mp rfl)).symm.trans hc⟩
  rw [← hf]
  exact map_cover D he hd ((punctured_cover he).mpr hx)

theorem source_spectrum (hj : Valid d j) (hn : 2 ≤ d-j) :
    (∃ A, Arrow A (D.twoPoint j) ∧ count k A = r) ↔ r ≤ d-j-2 ∧ Available k r := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨source_upper hD k hj hA,count_available k A⟩
  exact fun h ↦ source_lower hD k hj rfl hn h.1 h.2



theorem two_fixed (σ : ℂ ≃+* ℂ) (j : ℕ) :
    twistOrder σ _ (D.twoPoint j) = D.twoPoint j := by
  rw [Diagram.twoPoint,hD]
  exact congrArg D.map (by funext i; simp only [pair,Function.comp_apply]; split <;> simp)

theorem fixed_sources (j : ℕ) : FixedFamily k ∅ {A | Arrow A (D.twoPoint j)} := by
  intro σ _ A ha
  have hh := (twist_arrow σ A (D.twoPoint j)).mpr ha
  rw [two_fixed hD] at hh
  exact hh

theorem source_dimension_iff (hj : Valid d j) (hn : 2 ≤ d-j) (r : ℕ) :
    natDim r ≤ affineDim (code '' {A | Arrow A (D.twoPoint j)}) ↔ r ≤ d-j-2 := by
  letI := prime_countable
  rw [(fixed_sources hD ⊥ j).code_dimension (constructible_sources _)]
  exact (source_spectrum hD ⊥ hj hn).trans (and_iff_left (available_countable _ _))

theorem source_dimension (hj : Valid d j) (hn : 2 ≤ d-j) :
    affineDim (code '' {A | Arrow A (D.twoPoint j)}) = natDim (d-j-2) := by
  letI := prime_countable
  let S := {A | Arrow A (D.twoPoint j)}
  obtain ⟨A,ha,_⟩ := (source_spectrum hD ⊥ hj hn).mpr ⟨le_rfl,available_countable _ _⟩
  obtain ⟨r,hr⟩ := Fibers.affine_nat (S := code '' S) ⟨_,A,ha,rfl⟩
  have h1 := (source_dimension_iff hD hj hn r).mp hr.ge
  have h2 := natDim_le_natDim.mp (((source_dimension_iff hD hj hn _).mpr le_rfl).trans_eq hr)
  exact hr.trans (congrArg natDim (le_antisymm h1 h2))

end FiniteHilbert.BinaryForms.Marked
