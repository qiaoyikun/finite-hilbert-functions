import FiniteHilbert.BinaryClassification
import FiniteHilbert.ScalarShort
import FiniteHilbert.BinaryShort
import FiniteHilbert.ScalarBound
import FiniteHilbert.ScalarPatterns

/-! When do the two kinds of binary Hasse diagrams have the
same unlabelled order? Precisely for the two short chains. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}
variable {i j : ℕ} {G : HF} {e : ℕ} {T : Set (Classes G)} {L : Subfield ℂ}
variable {D} {E : Diagram G e} (h : FieldVertices D k S) (g : FieldVertices E L T)

open LongScalar.Projection Marked
open scoped ENat
variable {n : ℕ} (he : n+2 < e) (hd : 2 ≤ d)

theorem scalar_univ (k : Subfield ℂ) (hs : n ≤ 2) (he : n+2 < e) :
    vertices k n e = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ (all_integral he hs a).extend k

theorem into_scalar (q : S ≃o vertices L n e) :
    q (bottom (by omega : 0 < d) h) = LongScalar.Projection.bottom he L := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x,hx⟩ := q.surjective (LongScalar.Projection.bottom he L)
    rw [← hx,q.le_iff_le]
    exact D.bot (by omega) _
  exact LongScalar.least _ he _

include hd he h

theorem cross_bound (q : S ≃o vertices L n e) : d = n+2 ∧ n ≤ 1 := by
  have hd' : 0 < d := by omega
  have ho := into_scalar h he hd q
  have hn : {a : S | Arrow a (bottom hd' h)}.encard =
      {b : vertices L n e | Arrow b (LongScalar.Projection.bottom he L)}.encard := by
    rw [← ho]
    exact Set.encard_congr (q.toEquiv.subtypeEquiv fun a ↦ (apply_covBy_apply_iff q).symm)
  have h1 : {b : vertices L n e | Arrow b (LongScalar.Projection.bottom he L)} =
      {constantVertex he L} := Set.ext fun b ↦ first he L b
  rw [bottom_size,h1,Set.encard_singleton] at hn
  have hh : d/2 = 1 := Nat.cast_injective (hn.trans Nat.cast_one.symm)
  have hi : Valid d 1 := ⟨le_rfl,hh.ge⟩
  have hc : q (atom h hi) = constantVertex he L := by
    rw [← first he L,← ho]
    exact (apply_covBy_apply_iff q).mpr (atom_arrow h hd' hi)
  have hs := joint_congr q (atom h hi) (atom h hi)
  rw [same_size,hc] at hs
  have ht : joint (constantVertex he L) (constantVertex he L) =
      {b | Arrow b (constantVertex he L)} := by ext a; simp [joint]
  rw [ht,degree he L] at hs
  rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl
  · have hz : n = 0 := Nat.cast_injective (show (n : ℕ∞) = ↑(0 : ℕ) by
      rw [← hs]; simp)
    omega
  have hz : n = 1 := Nat.cast_injective (show (n : ℕ∞) = ↑(1 : ℕ) by
    rw [← hs]; simp)
  omega

theorem cross_classification (L : Subfield ℂ) :
    Nonempty (S ≃o vertices L n e) ↔ d = n+2 ∧ n ≤ 1 := by
  constructor
  · exact fun ⟨q⟩ ↦ cross_bound h he hd q
  rintro ⟨rfl,hs⟩
  rw [univ_of_small h (by omega),scalar_univ L (by omega) he]
  exact ⟨OrderIso.Set.univ.trans ((D.shortChain hd (by omega)).symm.trans
    ((LongScalar.shortChain hd he (by omega)).trans OrderIso.Set.univ.symm))⟩

omit h in
theorem cross_full (D : Diagram H d) :
    Nonempty (Classes H ≃o Space n e) ↔ d = n+2 ∧ n ≤ 1 := by
  have ht : vertices ⊤ n e = Set.univ := by
    rw [vertices,LongScalar.Projection.fixed he]
    exact Set.eq_univ_of_forall fun a ↦ top_unique (base_le_moduliField ⊤ a)
  have hh := cross_classification (all_vertices D) he hd ⊤
  rw [ht] at hh
  constructor
  · rintro ⟨q⟩
    exact hh.mp ⟨OrderIso.Set.univ.trans (q.trans OrderIso.Set.univ.symm)⟩
  intro h₁
  obtain ⟨q⟩ := hh.mpr h₁
  exact ⟨OrderIso.Set.univ.symm.trans (q.trans OrderIso.Set.univ)⟩

end FiniteHilbert.BinaryForms.Common
