import FiniteHilbert.FullLayers
import FiniteHilbert.StretchDimensions

/-!
# A sharp lower bound for presentation-orbit dimension

A word t with exactly a surviving products with variables forces
a(n − a) distinct replacements. At least one such a lies strictly
between zero and n unless the standard set is a full truncation.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert
namespace Monomial
variable {H : HF} {D : Finset (Word (embDim H))}

def extensions {n : ℕ} (D : Finset (Word n)) (t : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ {i}+t ∈ D

theorem mem_extensions {n : ℕ} {D : Finset (Word n)} {t : Word n} {i : Fin n} :
    i ∈ extensions D t ↔ {i}+t ∈ D := by simp [extensions]

theorem Diagram.cross_bound (h : Diagram H D) (t : Word (embDim H)) :
    (embDim H - (extensions D t).card) * (extensions D t).card ≤ (obstructions D).card := by
  have hc : (extensions D t)ᶜ.card = embDim H - (extensions D t).card := by
    rw [Finset.card_compl,Fintype.card_fin]
  rw [← hc,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p ↦ (p.1,({p.2} : Word (embDim H))))
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hh : {j}+t ∈ D := mem_extensions.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_erase.mpr ⟨Multiset.singleton_ne_zero j,h.singles j⟩⟩,
      t,h.down _ _ hh,?_,hh⟩
    exact fun he ↦ (Finset.mem_compl.mp hi) (mem_extensions.mpr he)
  exact fun _ _ _ _ he ↦ Prod.ext (Prod.mk.inj he).1
    (Multiset.singleton_inj.mp (Prod.mk.inj he).2)

theorem Diagram.obstruction_bound (h : Diagram H D) (hw : wellFormed H = true)
    (hf : ¬ (H = [1] ∨ f1 H = true)) :
    2 ≤ embDim H ∧ embDim H - 1 ≤ (obstructions D).card := by
  have hn := mt (h.full_of_all_moves hw) hf
  push_neg at hn
  obtain ⟨i,j,t,hi,hj⟩ := hn
  let A := extensions D t
  have hl : 0 < A.card := Finset.card_pos.mpr ⟨i,mem_extensions.mpr hi⟩
  have hu : 0 < embDim H - A.card := by
    have ha : 0 < Aᶜ.card := Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr (mt mem_extensions.mp hj)⟩
    rwa [Finset.card_compl,Fintype.card_fin] at ha
  refine ⟨by omega,le_trans ?_ (h.cross_bound t)⟩
  change embDim H - 1 ≤ (embDim H - A.card)*A.card
  have h₁ : 1*A.card ≤ (embDim H-A.card)*A.card := Nat.mul_le_mul_right _ hu
  have h₂ : (embDim H-A.card-1)*1 ≤ (embDim H-A.card-1)*A.card :=
    Nat.mul_le_mul_left _ hl
  rw [one_mul] at h₁
  rw [mul_one,Nat.sub_mul (embDim H-A.card) 1 A.card,one_mul] at h₂
  omega

end Monomial
namespace Presentation
open Monomial
variable {H : HF}

theorem zero_iff (a : Classes H) :
    fiberDimension a = 0 ↔ H = [1] ∨ f1 H = true := by
  obtain ⟨b,hb,T,_⟩ := shifted_below a
  have hd := Table.presentation_dim T ((eq_ofLaw_iff (ofLaw b) b).mp rfl)
  have hm := T.isDiagram b.property
  constructor
  · intro he
    by_contra hn
    have hl := hm.obstruction_bound b.property.1 hn
    have ht := (fiberDimension_strictMono H).monotone hb
    omega
  intro hf
  have hc : Nat.card (Classes H) = 1 := by
    rcases hf with hf | hf
    · rw [hf]
      exact field_card
    exact full_card_of_test hf
  have he := (Nat.card_eq_one_iff_unique.mp hc).1.elim a (ofLaw b)
  rw [he,hd,hm.no_obstructions hf,Finset.card_empty]

theorem lower_bound (a : Classes H) (hf : ¬ (H = [1] ∨ f1 H = true)) :
    embDim H - 1 ≤ fiberDimension a ∧
    (¬ ClosedOrbit a → embDim H ≤ fiberDimension a) := by
  obtain ⟨b,hb,T,hs⟩ := shifted_below a
  have hd := Table.presentation_dim T ((eq_ofLaw_iff (ofLaw b) b).mp rfl)
  have hl := (T.isDiagram b.property).obstruction_bound b.property.1 hf
  have ht := (fiberDimension_strictMono H).monotone hb
  refine ⟨by omega,fun hn ↦ ?_⟩
  have hne : ofLaw b ≠ a := fun he ↦ hn (he ▸ shifted_closed b T hs)
  have := (fiberDimension_strictMono H) (lt_of_le_of_ne hb hne)
  omega

theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Classes (Stretch.hilbert n 1), ClosedOrbit a ∧ fiberDimension a = n-1 := by
  let i : Fin n := ⟨0,by omega⟩
  let e := Stretch.diagram (by omega : 1 ≤ n) (by decide : 1 ≤ 1)
  refine ⟨e i,(closedOrbit_iff _).mpr ?_,?_⟩
  · intro b _
    obtain ⟨j,rfl⟩ := e.surjective b
    exact e.monotone (show i ≤ j from Nat.zero_le _)
  have h := Stretch.dimension (by omega) (by decide : 1 ≤ 1) i
  simpa [e,i] using h

end Presentation
end FiniteHilbert
