import FiniteHilbert.WeightPartitions
import FiniteHilbert.BinaryValencies
import FiniteHilbert.QuarticValencies

/-! The quartic parameter exactly on the four-distinct-root stratum. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

def quartic : BinaryForms.Diagram H 4 := outputDiagram (d := 4) (by decide)

theorem distinct_iff (u : Vec 4) : distinct u = 4 ↔ Function.Injective u := by
  simpa [distinct,support,Set.InjOn,Function.Injective] using
    (Finset.card_image_iff (s := Finset.univ) (f := u))

open BinaryForms.Exact in
theorem multiplicities {u : Vec 4} (h : 3 ≤ distinct u) :
    (sizes u).card = 1 ↔ Function.Injective u := by
  obtain ⟨l,hl,he⟩ := exists_list u
  have hp : ∀ p ∈ partitions 4, 3 ≤ p.length → ((folded 4 p).card = 1 ↔ p.length = 4) := by
    decide
  rw [← distinct_iff,folded_of he,length_of he]
  rw [length_of he] at h
  exact hp l (mem_partitions.mpr hl) h

theorem quartic_regular {u : Vec 4} {t : Option ℂ} (h : quartic.map u = diagram (.regular t)) :
    Function.Injective u ↔ t ≠ some special := by
  have hm : IsMax (quartic.map u) := h.symm ▸ (TerminalQuartic.maximal_iff _).mpr ⟨_,rfl⟩
  rw [quartic.maximal] at hm
  have hu : 3 ≤ distinct u := by omega
  have he := quartic.valencies_many hu
  rw [h,valencies_regular] at he
  have hs := congrArg Prod.snd he
  rw [← multiplicities hu]
  by_cases ht : t = some special
  · simp only [if_pos ht] at hs
    simp [ht]
    intro hk
    rw [hk] at hs
    norm_num at hs
  simp only [if_neg ht] at hs
  simpa [ht] using hs.symm

abbrev Parameter := {t : Option ℂ // t ≠ some special}

theorem parameter_of_roots {u : Vec 4} (hu : Function.Injective u) :
    ∃ t : Parameter, quartic.map u = diagram (.regular t.val) := by
  have hm : IsMax (quartic.map u) := (quartic.maximal _).mpr (by rw [(distinct_iff u).mpr hu])
  obtain ⟨v,hv⟩ := diagram.surjective (quartic.map u)
  rw [← hv,TerminalQuartic.maximal_iff] at hm
  obtain ⟨t,rfl⟩ := hm
  exact ⟨⟨t,(quartic_regular hv.symm).mp hu⟩,hv.symm⟩

theorem roots_of_parameter (t : Parameter) :
    ∃ u : Vec 4, Function.Injective u ∧ quartic.map u = diagram (.regular t.val) := by
  obtain ⟨u,hu⟩ := quartic.onto (diagram (.regular t.val))
  exact ⟨u,(quartic_regular hu).mpr t.property,hu⟩

end FiniteHilbert.Segre.Four
