import FiniteHilbert.TerminalOneDiagram

/-!
# All infinite incoming valencies in terminal modality one
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {x b : Classes H}
include h hp

theorem one_below (x : Classes H) : (Set.Iio x).Finite :=
  (h.finite_exceptional hp).subset fun _ hy ht ↦ no_above ht x hy

theorem one_above (b : Classes H) : b ∈ common (Classes H) ↔
    ((Set.Ioi b)ᶜ).Finite := by
  constructor
  · exact fun hb ↦ (h.finite_exceptional hp).subset
      fun _ hn ht ↦ hn ((common_iff ht).mpr hb)
  intro hf
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun he ↦ hp.not_lt (h.finite_iff.mp he)
  simpa using hf.infinite_compl

theorem one_incoming (b : Classes H) :
    {a | Arrow a b}.Infinite ↔
      b ∈ common (Classes H) ∧ ∀ c ∈ common (Classes H), ¬ b < c := by
  constructor
  · intro hi
    obtain ⟨a,ha,hx⟩ := (hi.diff (h.finite_exceptional hp)).nonempty
    exact (cover_iff (show a ∈ typical (Classes H) from not_not.mp hx)).mp ha
  intro hb
  apply Set.Infinite.mono (s := typical (Classes H)) (fun _ ha ↦ (cover_iff ha).mpr hb)
  exact Set.infinite_coe_iff.mp ((h.typical_card hp).some.infinite_iff.mpr inferInstance)

theorem one_sources (b : Classes H) :
    {a | Arrow a b}.Finite ∨
      ({a | Arrow a b}ᶜ.Finite ∧ Nonempty ({a // Arrow a b} ≃ ℂ)) := by
  rcases Set.finite_or_infinite {a | Arrow a b} with hf|hi
  · exact .inl hf
  exact .inr ⟨(h.finite_exceptional hp).subset fun _ hn ht ↦
    hn ((cover_iff ht).mpr ((h.one_incoming hp b).mp hi)),
    (Moduli.constructible_sources b).continuum hi⟩

end FiniteHilbert.Terminal.Shape
