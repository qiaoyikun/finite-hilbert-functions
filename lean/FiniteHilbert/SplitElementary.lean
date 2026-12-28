import FiniteHilbert.ProfileWitness
import FiniteHilbert.DiagramLanguage

/-! Tarski–Vaught for every set containing the split vertices of
a binary diagram. Swap any missing witness with a split one, fixing
the finite tuple of parameters. No closedness assumption on k. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open FirstOrder Diagrams
variable {n : ℕ}

def Twins.automorphism (h : Twins x y) : language.Equiv (Classes H) (Classes H) where
  toEquiv := h.swap.toEquiv
  map_fun' := fun {_} f ↦ Empty.elim f
  map_rel' := by
    intro m r a
    change Symbol m at r
    cases r with
    | le => exact h.swap.le_iff_le
    | arrow => exact h.swap_arrow _ _
    | dimension j => exact iff_of_eq (congrArg (· = j) (h.swap_dimension (a 0)))

theorem Twins.replace (h : Twins x y) (p : language.BoundedFormula Empty (n+1))
    (t : Fin n → Classes H) (hx : x ∉ Set.range t) (hy : y ∉ Set.range t) :
    p.Realize default (Fin.snoc t y) ↔ p.Realize default (Fin.snoc t x) := by
  have ht : h.automorphism ∘ t = t := by
    funext i
    exact Equiv.swap_apply_of_ne_of_ne (fun he ↦ hx ⟨i,he⟩) (fun he ↦ hy ⟨i,he⟩)
  have he : h.automorphism x = y := Equiv.swap_apply_left _ _
  have ha := Language.StrongHomClass.realize_boundedFormula h.automorphism p
    (v := default) (xs := Fin.snoc t x)
  rwa [Subsingleton.elim (h.automorphism ∘ (default : Empty → Classes H)) default,
    Fin.comp_snoc,ht,he] at ha

def subdiagram (S : Set (Classes H)) : language.Substructure (Classes H) where
  carrier := S
  fun_mem := fun {_} f ↦ Empty.elim f

theorem ExchangeSystem.elementary (h : ExchangeSystem k S) :
    (subdiagram S).IsElementary := by
  apply Language.Substructure.isElementary_of_exists
  intro n p t a ha
  by_cases ha' : a ∈ S
  · exact ⟨⟨a,ha'⟩,ha⟩
  let x : Fin n → Classes H := Subtype.val ∘ t
  have hx : a ∉ Set.range x := by
    rintro ⟨i,rfl⟩
    exact ha' (t i).property
  obtain ⟨b,hb,hn,ht⟩ := h.fresh a ha' _ (Set.finite_range x)
  exact ⟨⟨b,hb⟩,(ht.replace p x hx hn).mpr ha⟩

theorem Diagram.elementary (hd : 0 < d) (h : D.split k ⊆ S) :
    (subdiagram S).IsElementary :=
  (D.exchange hd h).elementary

theorem Diagram.transfer (hd : 0 < d) (h : D.split k ⊆ S)
    (p : language.Formula (Fin n)) (t : Fin n → subdiagram S) :
    p.Realize (fun i ↦ (t i).val) ↔ p.Realize t :=
  D.elementary hd h p t

end FiniteHilbert.BinaryForms
