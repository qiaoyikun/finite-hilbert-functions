import FiniteHilbert.QuaternaryFields
import FiniteHilbert.QuaternaryLabels

/-! Field and label tests before choosing integral multiplication tables. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

open TerminalQuartic (Q)

variable (k : Subfield ℂ)

theorem regular_mem {s : Option ℂ} (hs : s.getD 0 ∈ k) :
    (Q.regular s).a ∈ k ∧ (Q.regular s).b ∈ k := by
  cases s with
  | none => exact ⟨k.zero_mem,k.one_mem⟩
  | some t =>
    simp only [Q.regular]
    split
    · exact ⟨k.one_mem,k.zero_mem⟩
    exact ⟨hs,hs⟩

theorem required (v : Vertex) (h : HasForm k (diagram v)) : v.scalar ∈ k :=
  moduliField_le_of_form le_rfl h ((invariant v).mem k)

theorem moving_form (t : Parameter) : HasForm k (generic t) ↔ t.val.getD 0 ∈ k := by
  refine ⟨required k (.moving t),fun ht ↦ ?_⟩
  obtain ⟨ha,hb⟩ := regular_mem k ht
  exact linearization_form (moving_model t) ha hb

theorem labeled_over (l : Label) : l.vertex.scalar ∈ k := by
  cases l with
  | core => exact k.zero_mem
  | moving t =>
    change (t.val.map Rat.cast).getD 0 ∈ k
    cases t.val with
    | none => exact k.zero_mem
    | some t => exact SubfieldClass.ratCast_mem k t

theorem parameter_label (t : Parameter) (ht : t.val.getD 0 ∈ (⊥ : Subfield ℂ)) :
    ∃ s : RationalParameter, Label.parameter s = t := by
  rcases t with ⟨(_ | z),h⟩
  · exact ⟨⟨none,by simp⟩,rfl⟩
  have hz : z ∈ (Rat.castHom ℂ).fieldRange := (bot_le : (⊥ : Subfield ℂ) ≤ _) ht
  obtain ⟨u,hu⟩ := RingHom.mem_fieldRange.mp hz
  have h' : some (u : ℚ) ≠ some (-27/64) := by
    intro he
    have hf := (TerminalQuartic.Label.cast_special _).mpr he
    apply h
    rw [← hu]
    exact hf
  exact ⟨⟨some u,h'⟩,Subtype.ext (congrArg some hu)⟩

theorem label_iff (v : Vertex) :
    (∃ l : Label, l.vertex = v) ↔ v.scalar ∈ (⊥ : Subfield ℂ) := by
  constructor
  · rintro ⟨l,rfl⟩
    exact labeled_over _ _
  cases v with
  | core i => exact fun _ ↦ ⟨.core i,rfl⟩
  | moving t =>
    intro h
    obtain ⟨s,rfl⟩ := parameter_label t h
    exact ⟨.moving s,rfl⟩

end FiniteHilbert.Segre.Four
