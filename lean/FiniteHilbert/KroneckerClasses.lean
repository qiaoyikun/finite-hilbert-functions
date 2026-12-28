import FiniteHilbert.AdmissibleDecomposition
import FiniteHilbert.AdjoinKroneckerBlock

/-! Give the precise domain of the block presentations of algebra classes. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}

def Presents (L : List ℕ) (H : Projection r 2) (x : Classes [1,n,2]) : Prop :=
  ∃ A : Projection n 2, law A ∈ orbit x ∧ Compression.Decomposition A L H

theorem presentation (x : Classes [1,n,2]) :
    ∃ (L : List ℕ) (r : ℕ) (H : Projection r 2), Presents L H x := by
  obtain ⟨A,ha⟩ := projection_in_orbit x
  obtain ⟨L,r,H,h⟩ := decomposition A
  exact ⟨L,r,H,A,ha,h⟩

theorem Presents.singular (h : Presents L H x) :
    x ∈ SingularPencil.locus n ↔ L ≠ [] := by
  obtain ⟨A,ha,h⟩ := h
  rw [SingularPencil.in_locus ha,list_nonempty_iff h]

theorem presents_iff :
    (∃ x : Classes [1,n,2], Presents L H x) ↔
      n = r + blockSize L ∧ ¬ SingularPencil.Singular H ∧
      ((∃ k ∈ L, 0 < k) ∨ Function.Surjective H) := by
  constructor
  · rintro ⟨x,A,ha,h⟩
    exact ⟨h.size_eq,h.regular,(list_onto h).mp (surj_of_orbit ha)⟩
  rintro ⟨hd,hr,ho⟩
  obtain ⟨A,h⟩ := realize_list hr hd
  have ha := (list_onto h).mpr ho
  have hn := Nat.zero_lt_of_lt (surjective_iff.mp ha first first_ne)
  let X : Locus [1,n,2] := ⟨law A,SymSq.mem hn (by decide) ha⟩
  exact ⟨ofLaw X,A,law_in_orbit X,h⟩

end FiniteHilbert.Segre.Kronecker
