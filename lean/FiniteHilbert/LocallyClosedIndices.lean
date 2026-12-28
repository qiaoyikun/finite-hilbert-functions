import FiniteHilbert.IndexSpecialization
import FiniteHilbert.LocallyClosedArrows
import FiniteHilbert.NearMinimalIndices

/-! Obtain local closedness and the ambient covers using finitely many defect tests. -/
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
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}

theorem defects_locallyClosed (n p : ℕ) (L : List ℕ) :
    IsLocallyClosed {x : Classes [1,n,2] | ∀ j, 1 ≤ j → j ≤ p → indexDefect x j = excess L j} := by
  induction p with
  | zero =>
    convert (isClosed_univ (X := Classes [1,n,2])).isLocallyClosed using 1
    exact Set.eq_univ_of_forall fun _ _ _ _ ↦ by omega
  | succ p ih =>
    let d := excess L (p+1)
    let S := {x : Classes [1,n,2] | indexDefect x (p+1) = d}
    have hc : IsLocallyClosed S := by
      refine ⟨_,_,(defect_closed n (p+1) (d+1)).isOpen_compl,defect_closed n (p+1) d,?_⟩
      ext x
      simp only [S,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_compl_iff]
      omega
    convert ih.inter hc using 1
    ext x
    constructor
    · intro h
      exact ⟨fun j hj hj' ↦ h j hj (by omega),h (p+1) (by omega) le_rfl⟩
    rintro ⟨h,g⟩ j hj hj'
    rcases hj'.eq_or_lt with rfl | hl
    · exact g
    exact h j hj (by omega)

theorem index_iff_tests (hx : x ∈ indexSet n L r) :
    y ∈ indexSet n L r ↔ ∀ j, 1 ≤ j → j ≤ (n+1)/2 → indexDefect y j = excess L j := by
  constructor
  · rintro ⟨H,h⟩ j _ _
    exact h.defect_eq j
  intro he
  obtain ⟨H,A,ha,h⟩ := hx
  obtain ⟨M,s,R,B,hb,g⟩ := presentation y
  have hp : M.Perm L := (tests_iff g h).mp fun j hj hj' ↦
    (defect_spec hb j).symm.trans ((he j hj hj').trans (total_defect h j).symm)
  have hu := Presents.reorder (x := y) (H := R) ⟨B,hb,g⟩ hp
  have hs : s = r := Nat.add_right_cancel (hu.size.symm.trans h.size_eq)
  subst s
  exact ⟨R,hu⟩

theorem index_locallyClosed (n : ℕ) (L : List ℕ) (r : ℕ) :
    IsLocallyClosed (indexSet n L r) := by
  rcases (indexSet n L r).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact isClosed_empty.isLocallyClosed
  rw [Set.ext fun y ↦ index_iff_tests (y := y) hx]
  exact defects_locallyClosed _ _ _

theorem index_arrow (x y : indexSet n L r) : Arrow x.val y.val ↔ Arrow x y :=
  Moduli.locallyClosed_arrow (index_locallyClosed _ _ _) x y

end FiniteHilbert.Segre.Kronecker
