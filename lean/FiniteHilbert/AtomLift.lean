import FiniteHilbert.AtomPieces

/-!
# Lifting a label permutation by arbitrary equivalences on the source fibres

The formula is valid across presentations and subfields. It gives
all order isomorphisms once the possible permutations are known.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

def Admissible (d : ℕ) (p : Equiv.Perm ℕ) := ∀ i, ¬ Valid d i → p i = i

variable {p : Equiv.Perm ℕ}

theorem Admissible.valid (hp : Admissible d p) (i : ℕ) :
    Valid d i ↔ Valid d (p i) := by
  constructor
  · intro hi
    by_contra hn
    exact hn ((p.injective (hp _ hn)).symm ▸ hi)
  intro hi
  by_contra hn
  exact hn (hp i hn ▸ hi)

def relabel (hp : Admissible d p) : LabelsOf d ≃ LabelsOf d :=
  p.subtypeEquiv hp.valid

abbrev Matching (p : Equiv.Perm ℕ) :=
  ∀ J, ↥(exactSet h J) ≃ ↥(exactSet g (J.image p))

variable {h g} (hp : Admissible d p) (f : Matching h g p)

def onLabels (p : Equiv.Perm ℕ) : Equiv.Perm (Finset ℕ) where
  toFun J := J.image p
  invFun J := J.image p.symm
  left_inv J := by simp [Finset.image_image]
  right_inv J := by simp [Finset.image_image]

def rearrange (hp : Admissible d p) (f : Matching h g p) : Pieces h ≃ Pieces g :=
  Equiv.optionCongr (Equiv.sumCongr (relabel hp) (Equiv.sigmaCongr
    (β₁ := fun J ↦ ↥(exactSet h J)) (β₂ := fun J ↦ ↥(exactSet g J)) (onLabels p) f))

theorem rearrange_top (J : Finset ℕ) (x : ↥(exactSet h J)) :
    rearrange hp f (some (.inr ⟨J,x⟩)) = some (.inr ⟨_,f J x⟩) := rfl

theorem below_iff (x y : Pieces h) :
    below g (rearrange hp f x) (rearrange hp f y) ↔ below h x y := by
  rcases x with (_|i|⟨I,x⟩) <;> rcases y with (_|j|⟨J,y⟩) <;> try exact Iff.rfl
  change p i.val ∈ J.image p ↔ i.val ∈ J
  simp [Finset.mem_image,p.injective.eq_iff]

def liftMap (hd : 0 < d) (hp : Admissible d p) (f : Matching h g p) : S ≃ T :=
  (coordinates h hd).symm.trans ((rearrange hp f).trans (coordinates g hd))

theorem lift_apply (hd : 0 < d) (x : Pieces h) :
    liftMap hd hp f (assemble h hd x) = assemble g hd (rearrange hp f x) := by
  change coordinates g hd (rearrange hp f ((coordinates h hd).symm (coordinates h hd x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def lift (hd : 0 < d) (hp : Admissible d p) (f : Matching h g p) : S ≃o T where
  toEquiv := liftMap hd hp f
  map_rel_iff' := by
    intro x y
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq,(liftMap hd hp f).injective.eq_iff]
    obtain ⟨x,rfl⟩ := assemble_onto h hd x
    obtain ⟨y,rfl⟩ := assemble_onto h hd y
    rw [lift_apply,lift_apply,assemble_lt,assemble_lt,below_iff]

theorem lift_bottom (hd : 0 < d) : lift hd hp f (bottom hd h) = bottom hd g :=
  lift_apply hp f hd none

theorem lift_atom (hd : 0 < d) (hi : Valid d i) :
    lift hd hp f (atom h hi) = atom g ((hp.valid i).mp hi) :=
  lift_apply hp f hd (some (.inl ⟨i,hi⟩))

theorem lift_source (hd : 0 < d) (x : ↥(exactSet h J)) :
    lift hd hp f x.val = (f J x).val :=
  lift_apply hp f hd (some (.inr ⟨J,x⟩))

end FiniteHilbert.BinaryForms.Common
