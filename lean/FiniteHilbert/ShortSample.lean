import FiniteHilbert.TerminalSample
import FiniteHilbert.DepthOne

/-!
# Saving one vertex for sentences without parameters

If an exceptional vertex has maximal orbit dimension, it can be
used in the very last move when the other chosen vertices are regular.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
variable {m : ℕ}
open FirstOrder Diagrams BinaryForms

theorem short_sample (hs : (regular H)ᶜ ⊆ S) {y : Classes H}
    (hy : y ∈ topLevel H) (hy' : y ∉ regular H)
    {f : Fin m → Classes H} (hi : Function.Injective f)
    (hr : ∀ i, f i ∈ S ∩ regular H) : Tests S (m+1) := by
  apply tests_of_moves
  intro l v r hd x hx
  have hreg : x ∈ regular H := by_contra fun hh ↦ hx (hs hh)
  let u := Subtype.val ∘ v
  have hn : x ∉ Set.range u := by
    rintro ⟨i,rfl⟩
    exact hx (v i).property
  by_cases ha : ∀ i, f i ∈ Set.range u
  · choose j hj using ha
    have hj' : Function.Injective j :=
      fun i k h ↦ hi ((hj i).symm.trans ((congrArg u h).trans (hj k)))
    have hl : m ≤ l := by simpa using Fintype.card_le_of_injective j hj'
    have hb : Function.Bijective j :=
      (Fintype.bijective_iff_injective_and_card j).mpr ⟨hj',by simp; omega⟩
    have hv (i : Fin l) : u i ∈ regular H := by
      obtain ⟨i,rfl⟩ := hb.2 i
      rw [hj]
      exact (hr i).2
    refine ⟨y,hs hy',top_exchange r (by omega) (fun i ↦ (hv i).2) hreg.2 hy hn ?_⟩
    rintro ⟨i,rfl⟩
    exact hy' (hv i)
  push_neg at ha
  obtain ⟨i,hi⟩ := ha
  exact ⟨f i,(hr i).1,(regular_twins hreg (hr i).2).replace r u hn hi⟩

end FiniteHilbert.Terminal.Shape
