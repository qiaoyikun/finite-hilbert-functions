import FiniteHilbert.PatternCodes

/-!
# Matching finite subdiagrams with ambient data

An isomorphism of the induced orders preserves their own covers.
Ambient covers are recorded separately, as are the two ambient
valencies and the orbit dimensions.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Diagrams

variable {H : HF} {S T U : Set (Classes H)} {n : ℕ}

structure Matches (S T : Set (Classes H)) where
  iso : S ≃o T
  dimension : ∀ a, orbitDimension (iso a).val = orbitDimension a.val
  valency : ∀ a, valencies (iso a).val = valencies a.val
  ambient : ∀ a b, Arrow (iso a).val (iso b).val ↔ Arrow a.val b.val

theorem Matches.induced (e : Matches S T) (a b : S) :
    Arrow (e.iso a) (e.iso b) ↔ Arrow a b := apply_covBy_apply_iff e.iso

def Matches.symm (e : Matches S T) : Matches T S where
  iso := e.iso.symm
  dimension a := by simpa using (e.dimension (e.iso.symm a)).symm
  valency a := by simpa using (e.valency (e.iso.symm a)).symm
  ambient a b := by simpa using (e.ambient (e.iso.symm a) (e.iso.symm b)).symm

def Matches.trans (e : Matches S T) (f : Matches T U) : Matches S U where
  iso := e.iso.trans f.iso
  dimension a := (f.dimension _).trans (e.dimension a)
  valency a := (f.valency _).trans (e.valency a)
  ambient a b := (f.ambient _ _).trans (e.ambient a b)

def match_of_code (x : Fin n ≃ S) (y : Fin n → Classes H) (hy : ∀ i, y i ∈ T)
    (he : code y = code (fun i ↦ (x i).val)) (hf : T.Finite) (hc : S.ncard = T.ncard) :
    Matches S T := by
  let f (a : S) : T := ⟨y (x.symm a),hy _⟩
  have h := (code_eq_iff _ _).mp he
  have hr (a b : S) : (f a ≤ f b ↔ a ≤ b) ∧
      (Arrow (f a).val (f b).val ↔ Arrow a.val b.val) := by
    have h' := (h (x.symm a)).2.2 (x.symm b)
    rw [x.apply_symm_apply,x.apply_symm_apply] at h'
    exact h'
  have hi : Function.Injective f := fun a b hab ↦ le_antisymm
    ((hr a b).1.mp hab.le) ((hr b a).1.mp hab.ge)
  letI : Finite T := hf.to_subtype
  have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩
  refine ⟨⟨Equiv.ofBijective f hb,fun {a b} ↦ (hr a b).1⟩,?_,?_,fun a b ↦ (hr a b).2⟩
  · intro a
    have h' := (h (x.symm a)).1
    rw [x.apply_symm_apply] at h'
    exact h'
  intro a
  have h' := (h (x.symm a)).2.1
  rw [x.apply_symm_apply] at h'
  exact h'

end FiniteHilbert.Diagrams
