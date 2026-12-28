import FiniteHilbert.RegularReadout
import FiniteHilbert.SingularReadout
import FiniteHilbert.GramIndependence

/-! Classify a pair of symmetric rational four-by-four matrices over the complex numbers. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Gram ℚ} {x : Classes [1,4,2]} {l : Label}

def decode (A B : Gram ℚ) : Label :=
  match (detInput A B).classify with
  | none => .core (sing (singular A B))
  | some t => regular (measure (quadratic A B)) (measure (cubic A B)) t

def classify (A B : Gram ℚ) : Option Label :=
  if outputRank A B = 2 then some (decode A B) else none

theorem overC_injective : Function.Injective overC := Rat.cast_injective

theorem decode_correct (h : law (complexify A B) ∈ orbit x) :
    diagram (decode A B).vertex = x := by
  unfold decode
  split
  next he =>
    obtain ⟨j,rfl⟩ := (singular_iff _).mp ((det_none h).mp he)
    rw [← fixed_sing] at h ⊢
    rw [singular_correct overC overC_injective h]
    rfl
  next t ht =>
    rw [width_two A B overC overC_injective,width_three A B overC overC_injective]
    exact regular_correct h (det_some h ht)

theorem classify_none :
    classify A B = none ↔ ¬Function.Surjective (complexify A B) := by
  simp [classify,independent overC A B overC_injective,complexify]

theorem classify_iff :
    classify A B = some l ↔ law (complexify A B) ∈ orbit (diagram l.vertex) := by
  constructor
  · intro he
    have hs : Function.Surjective (complexify A B) :=
      Classical.byContradiction fun hn ↦ by rw [classify_none.mpr hn] at he; contradiction
    have hr := (independent overC A B overC_injective).mpr hs
    rw [classify,if_pos hr] at he
    obtain rfl := Option.some.inj he
    let z : Locus [1,4,2] := ⟨_,SymSq.mem (by decide) (by decide) hs⟩
    have hz : law (complexify A B) ∈ orbit (ofLaw z) := law_in_orbit z
    rwa [decode_correct hz]
  intro h
  rw [classify,if_pos ((independent overC A B overC_injective).mpr (surj_of_orbit h))]
  exact congrArg some (Label.injective (diagram.injective (decode_correct h)))

end FiniteHilbert.Segre.Four.Probe
