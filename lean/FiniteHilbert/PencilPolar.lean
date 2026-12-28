import FiniteHilbert.SignedDimensions
import FiniteHilbert.BinaryRealizations

/-!
# The relation plane in the binary cubic basis

The pairing of raw monomials is diagonal, with entries
1, 1/3, 1/3, 1. We retain the factors of three in the
equations of the perpendicular.
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Presentation Terminal Module
open HilbertModality.Binary (Gen)
open BinaryForms (xy)

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

variable {D : Space H}

theorem pair : Paired H H := ⟨rfl,rfl,shape,shape⟩

abbrev L : HF := [3,2]
abbrev term (j : ℕ) (hj : j ≤ 3) : W H := xy L j hj
abbrev x3 := term 0 (by decide)
abbrev x2y := term 1 (by decide)
abbrev xy2 := term 2 (by decide)
abbrev y3 := term 3 (by decide)

theorem polar_entry {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    pair.polar (term i hi) (term j hj) = (if j = i then 1 else 0)/((3 : ℕ).choose j : ℂ) := by
  apply (eq_div_iff (by exact_mod_cast Nat.choose_pos hj |>.ne')).mpr
  rw [mul_comm]
  exact (BinaryForms.polar_xy (L := L) (M := L) pair (term i hi) hj).trans
    (BinaryForms.xy_coeff hi hj)

def relation₁ (p : Point) : W H :=
  xy2 - (p.sign-p.form.c) • x3 - (2*p.form.b) • x2y

def relation₂ (p : Point) : W H :=
  y3 - (-2*p.form.d) • x3 - (3*(p.form.c+p.sign)) • x2y

def relations (p : Point) : Fin 2 → W H := ![relation₁ p,relation₂ p]

theorem independent (p : Point) : LinearIndependent ℂ (relations p) := by
  rw [linearIndependent_fin2]
  change relation₂ p ≠ 0 ∧ ∀ t : ℂ, t • relation₂ p ≠ relation₁ p
  constructor
  · intro he
    have h := congrArg (pair.polar y3) he
    simp only [relation₂,LinearMap.map_sub,LinearMap.map_smul,smul_eq_mul,x3,x2y,y3] at h
    norm_num [polar_entry,Nat.choose] at h
  intro t he
  have h := congrArg (pair.polar xy2) he
  simp only [relation₁,relation₂,LinearMap.map_sub,LinearMap.map_smul,smul_eq_mul,x3,x2y,y3,xy2] at h
  norm_num [polar_entry,Nat.choose] at h

theorem plane_eq (h₁ : relation₁ p ∈ plane D) (h₂ : relation₂ p ∈ plane D) :
    plane D = Submodule.span ℂ (Set.range (relations p)) := by
  have := finiteDimensional_trunc H
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h₁
    · exact h₂
  rw [finrank_span_eq_card (independent p),shape.plane_dim,Fintype.card_fin]

end FiniteHilbert.BinaryPencil
