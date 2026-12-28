import FiniteHilbert.SegreChart
import FiniteHilbert.SingularDiagram
import Mathlib.Data.Setoid.Basic

/-! The isomorphism classes of regular pencils as an explicit quotient of finite lists. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

open scoped Classical

open SingularPencil
variable {n : ℕ}

abbrev Lists (n : ℕ) := {L : Blocks ℂ // Admissible L ∧ size L = n}
abbrev RegularClasses (n : ℕ) := {x : Classes [1,n,2] // x ∉ locus n}

def Lists.point (d : Lists n) : Classes [1,n,2] :=
  ((admissible_iff d.property.2).mp d.property.1).choose

theorem Lists.represents (d : Lists n) : Represents d.val d.point :=
  ((admissible_iff d.property.2).mp d.property.1).choose_spec

def Lists.classOf (d : Lists n) : RegularClasses n := ⟨d.point,d.represents.regular⟩

theorem Lists.eq_iff (d e : Lists n) :
    d.classOf = e.classOf ↔ Match d.val e.val := by
  rw [← d.represents.eq_iff e.represents]
  exact Subtype.ext_iff

theorem Lists.onto (n : ℕ) : Function.Surjective (classOf (n := n)) := by
  rintro ⟨x,hx⟩
  obtain ⟨L,hL⟩ := (regular_iff x).mp hx
  let d : Lists n := ⟨L,hL.properties⟩
  exact ⟨d,Subtype.ext (d.represents.unique hL)⟩

def relation (n : ℕ) : Setoid (Lists n) := Setoid.ker (Lists.classOf (n := n))

def Types (n : ℕ) := Quotient (relation n)

def typeOf (d : Lists n) : Types n := Quotient.mk _ d

theorem same_type (d e : Lists n) : typeOf d = typeOf e ↔ Match d.val e.val :=
  Quotient.eq.trans (d.eq_iff e)

def classification (n : ℕ) : Types n ≃ RegularClasses n :=
  Setoid.quotientKerEquivOfSurjective _ (Lists.onto n)

theorem classification_spec (d : Lists n) :
    Represents d.val ((classification n) (typeOf d)).val :=
  d.represents

open SingularPencil.FourVariables

def dualClassification : Types 4 ≃ {y : Classes [1,4,8] // y ∉ dualLocus} :=
  (classification 4).trans (polar.toEquiv.subtypeEquiv fun x ↦ by
    change x ∉ locus 4 ↔ polar.symm (polar x) ∉ locus 4
    rw [polar.symm_apply_apply])

theorem dual_spec (d : Types 4) :
    DualPair ((classification 4) d).val (dualClassification d).val :=
  polar_pair _

end FiniteHilbert.Segre
