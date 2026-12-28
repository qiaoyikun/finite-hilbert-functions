import FiniteHilbert.DiagramDepth
import FiniteHilbert.TopLevel

/-!
# Quantifier-free formulas on the a fixed orbit dimension

Two tuples here differ only through the equality pattern of the entries.
-/
noncomputable section
open FiniteHilbert.Presentation
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {α : Type*} {n q : ℕ} {S : Set (Classes H)}

private theorem level_symbol {k d : ℕ} (r : Symbol k) {v w : Fin k → Classes H}
    (hv : ∀ i, orbitDimension (v i) = d) (hw : ∀ i, orbitDimension (w i) = d)
    (he : ∀ i j, v i = v j ↔ w i = w j) :
    interpret r v ↔ interpret r w := by
  have hl {x y : Classes H} (h : orbitDimension x = d) (g : orbitDimension y = d) :
      ¬ x < y := fun he ↦ (dimension_strictMono H he).ne (h.trans g.symm)
  cases r with
  | le =>
    change v 0 ≤ v 1 ↔ w 0 ≤ w 1
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq (a := w 0)]
    simp only [hl (hv 0) (hv 1),hl (hw 0) (hw 1),false_or,he]
  | arrow =>
    exact iff_of_false (fun h ↦ hl (hv 1) (hv 0) h.1)
      (fun h ↦ hl (hw 1) (hw 0) h.1)
  | dimension j => exact ((hv 0).trans (hw 0).symm).congr_left

theorem level_atomic {d : ℕ} (p : language.BoundedFormula Empty n) (hp : depth p = 0)
    {v w : Fin n → Classes H} (hv : ∀ i, orbitDimension (v i) = d)
    (hw : ∀ i, orbitDimension (w i) = d) (he : ∀ i j, v i = v j ↔ w i = w j) :
    p.Realize default v ↔ p.Realize default w := by
  induction p with
  | falsum => rfl
  | equal a b =>
    obtain ⟨i,hi⟩ := term_index (H := H) a
    obtain ⟨j,hj⟩ := term_index (H := H) b
    rw [BoundedFormula.Realize,BoundedFormula.Realize,hi,hi,hj,hj,he]
  | @rel l k r ts =>
    choose i hi using fun a ↦ term_index (H := H) (ts a)
    rw [BoundedFormula.Realize,BoundedFormula.Realize]
    simp only [hi]
    exact level_symbol r (v := v ∘ i) (w := w ∘ i)
      (fun _ ↦ hv _) (fun _ ↦ hw _) (fun _ _ ↦ he _ _)
  | imp p r ih jh =>
    rw [depth] at hp
    exact imp_congr (ih (by omega) hv hw he) (jh (by omega) hv hw he)
  | all p _ => simp [depth] at hp

theorem top_exchange (p : language.BoundedFormula Empty (n+1)) (hp : depth p = 0)
    {v : Fin n → Classes H} (hv : ∀ i, v i ∈ topLevel H) {x y : Classes H}
    (hx : x ∈ topLevel H) (hy : y ∈ topLevel H) (hnx : x ∉ Set.range v)
    (hny : y ∉ Set.range v) :
    p.Realize default (Fin.snoc v y) ↔ p.Realize default (Fin.snoc v x) := by
  classical
  have ht (a : Classes H) (ha : a ∈ topLevel H) :
      ∀ i, (Fin.snoc v a : Fin (n+1) → Classes H) i ∈ topLevel H := by
    intro i
    cases i using Fin.lastCases <;> simp [ha,hv]
  simp only [topLevel_eq] at ht hx hy
  apply level_atomic (d := maxFiber H + offset H) p hp (ht y hy) (ht x hx)
  have he : Equiv.swap y x ∘ v = v := by
    funext i
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hny ⟨i,h⟩) (fun h ↦ hnx ⟨i,h⟩)
  have hs : Equiv.swap y x ∘ Fin.snoc v y = Fin.snoc v x := by
    rw [Fin.comp_snoc,he,Equiv.swap_apply_left]
  intro i j
  rw [← hs]
  exact (Equiv.swap y x).injective.eq_iff.symm

end FiniteHilbert.Diagrams
