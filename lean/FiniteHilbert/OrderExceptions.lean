import FiniteHilbert.OrderedChange
import Mathlib.Algebra.Polynomial.Roots

/-! Distinct images of the ordered list under the projective stabilizer
give different images of an auxiliary point off a finite exceptional set. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

open Polynomial

abbrev Symmetries (u : Vec d) := ↥(lists u (invariant u))

theorem symmetry_exists (v : Symmetries u) :
    ∃ M : Change u (RingEquiv.refl ℂ), M.move ∘ u = v.val := by
  obtain ⟨hr,hi⟩ := mem_lists.mp v.property
  obtain ⟨π,hπ⟩ := mem_reorderings.mp hr
  have hm : u ∘ π ∈ images ((RingEquiv.refl ℂ) ∘ u) := by
    rw [← hπ]
    exact invariant_eq.mp hi.symm
  obtain ⟨M,hM⟩ := change_exists hm
  refine ⟨M,?_⟩
  rw [hπ,← hM]
  exact funext M.move_at

def symmetry (v : Symmetries u) := (symmetry_exists v).choose

theorem symmetry_at (v : Symmetries u) (i : Fin d) : (symmetry v).move (u i) = v.val i :=
  congrFun (symmetry_exists v).choose_spec i

private def topPoly (M : Change u (RingEquiv.refl ℂ)) := C M.B + X*C M.A
private def botPoly (M : Change u (RingEquiv.refl ℂ)) := C M.D + X*C M.C

def collision (v w : Symmetries u) :=
  topPoly (symmetry v) * botPoly (symmetry w) -
    topPoly (symmetry w) * botPoly (symmetry v)

theorem collision_zero (v w : Symmetries u) {x : ℂ}
    (hv : (symmetry v).bot x ≠ 0) (hw : (symmetry w).bot x ≠ 0) :
    (collision v w).IsRoot x ↔ (symmetry v).move x = (symmetry w).move x := by
  rw [IsRoot.def,collision,eval_sub,sub_eq_zero,Change.move,Change.move,div_eq_div_iff hv hw]
  simp only [topPoly,botPoly,eval_mul,eval_add,eval_X,eval_C,Change.top,Change.bot,
    RingEquiv.refl_apply]

theorem collision_ne {v w : Symmetries u} (hne : v ≠ w) : collision v w ≠ 0 := by
  intro h
  apply hne
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [← symmetry_at,← symmetry_at w i]
  apply (collision_zero _ _ ((symmetry v).bot_ne i) ((symmetry w).bot_ne i)).mp
  simp [h]

def exceptions (u : Vec d) : Finset ℂ :=
  Finset.univ.biUnion fun v : Symmetries u ↦
    Finset.univ.biUnion fun w : Symmetries u ↦ (collision v w).roots.toFinset

theorem distinct_moves {x : ℂ} (hx : x ∉ exceptions u)
    (hb : ∀ v : Symmetries u, (symmetry v).bot x ≠ 0) :
    Function.Injective fun v : Symmetries u ↦ (symmetry v).move x := by
  intro v w he
  by_contra hne
  apply hx
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨w,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (collision_ne hne)).mpr
      ((collision_zero v w (hb v) (hb w)).mpr he))⟩⟩

end FiniteHilbert.BinaryForms.Ordered
