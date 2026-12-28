import FiniteHilbert.CyclicIncoming
import FiniteHilbert.BinaryLocal

/-! Count all incoming arrows at each cyclic pencil using the existing binary calculation. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)

open scoped ENat

theorem lift_injective : Function.Injective (liftClass D hn) := by
  intro v w h
  exact le_antisymm ((lift_le D hn).mp h.le) ((lift_le D hn).mp h.ge)

theorem sources (v : Classes H) :
    {a | Arrow a (liftClass D hn v)} = liftClass D hn '' {w | Arrow w v} := by
  ext a
  simpa only [Set.mem_setOf_eq,Set.mem_image,eq_comm] using
    (incoming D hn (x := a) (v := v))

def sourcesEquiv (v : Classes H) : Moduli.Sources v ≃ Moduli.Sources (liftClass D hn v) := by
  change ↥{w | Arrow w v} ≃ ↥{a | Arrow a (liftClass D hn v)}
  rw [sources]
  exact Equiv.Set.image _ _ (lift_injective D hn)

theorem incoming_number (v : Classes H) :
    {a | Arrow a (liftClass D hn v)}.encard = (Moduli.valencies v).1 :=
  Set.encard_congr (sourcesEquiv D hn v).symm

theorem one_number :
    {a | Arrow a (liftClass D hn D.one)}.encard = ↑(n / 2) := by
  rw [incoming_number,D.valencies_one (by omega)]

theorem two_number {j : ℕ} (hj : BinaryForms.Valid n j) :
    {a | Arrow a (liftClass D hn (D.twoPoint j))}.encard =
      if n - j = 1 then 0 else if n - j = 2 then 1 else ⊤ := by
  rw [incoming_number,D.valencies_two hj]

theorem two_continuum {j : ℕ} (hj : BinaryForms.Valid n j) (hs : 3 ≤ n-j) :
    Nonempty (Moduli.Sources (liftClass D hn (D.twoPoint j)) ≃ ℂ) := by
  obtain ⟨e⟩ := D.continuum_sources hj hs
  exact ⟨(sourcesEquiv D hn _).symm.trans e⟩

theorem many_number (hu : 3 ≤ BinaryForms.distinct u) :
    {a | Arrow a (liftClass D hn (D.map u))}.encard = 0 := by
  rw [incoming_number,D.valencies_many hu]

end FiniteHilbert.Segre.Determinants
