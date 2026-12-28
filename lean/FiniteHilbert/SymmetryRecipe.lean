import FiniteHilbert.SymmetryLabels

/-!
# Order symmetries on printed labels

A generator is a list of simultaneous transpositions. Each bit
selects one entire generator. We certify the resulting action on
the same strings that appear in the diagram calculator.
-/

open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

open Calculator

abbrev Generator := List (String × String)
abbrev Recipe := List Generator

def swap : Generator → String → String
  | [], x => x
  | (a,b) :: g, x => if x = a then b else if x = b then a else swap g x

def applyBits : Recipe → List Bool → String → String
  | g :: s, b :: t, x => applyBits s t (if b then swap g x else x)
  | _, _, x => x

def generators : Row H → Recipe
  | .f4one 1 _ => [[("U3","V2")]]
  | .f4long 1 .. => [[("(1,2)","(2,1)")]]
  | .f6 .. => [[("z²","z")]]
  | .f7short | .f7long .. => [[("C*","R*"),("C+","R+"),("C0","R0")]]
  | .f8b => [[("D5","T4")]]
  | .f12 .. => [[("S0","D1")],[("D0","T2")],[("T0","O2")]]
  | _ => []

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {s : Recipe}

def Describes {P : Type*} [PartialOrder P] (s : Recipe) (name : P → String) : Prop :=
  ∃ m : Model P s.length, ∀ (b : Bits s.length) (x : P),
    applyBits s (List.ofFn b) (name x) = name (m.action b x)

theorem Describes.map {name : P → String} {f : Q → String} (h : Describes s name)
    (e : P ≃o Q) (he : ∀ x, f (e x) = name x) : Describes s f := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m.map e, fun b y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Model.map,Equiv.trans_apply,conjugate,Equiv.coe_fn_mk,
    OrderIso.trans_apply,e.symm_apply_apply,he,hm]

theorem Describes.of_rigid (h : Rigid P) (name : P → String) : Describes [] name := by
  refine ⟨h.model, fun _ _ ↦ rfl⟩

theorem empty_recipe (r : Row H) (hr : rank r.orderShape = 0) (h : generators r = []) :
    Describes (generators r) (display r) := by
  have m := model r
  rw [hr] at m
  rw [h]
  exact Describes.of_rigid m.rigid _

theorem Describes.unique {name : P → String} (h : Describes s name)
    (hi : Function.Injective name) (e : P ≃o P) :
    ∃! b : Bits s.length, ∀ x, applyBits s (List.ofFn b) (name x) = name (e x) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m.action.symm e,?_,?_⟩
  · intro x; rw [hm, m.action.apply_symm_apply]
  intro b hb
  apply m.action.injective
  rw [m.action.apply_symm_apply]
  exact OrderIso.ext (funext fun x ↦ hi ((hm b x).symm.trans (hb x)))

end FiniteHilbert.Symmetry
