import FiniteHilbert.FiniteRecordTest
import FiniteHilbert.FiniteRegularLower
import FiniteHilbert.SegreClassification

/-! Two finite tests on the words give the entire lower set of regular algebra classes. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {D : Lists n}

def Keep (D : Lists n) (w : Alphabet (rootsOf D.val) n) :=
  (∀ a ∈ rootsOf D.val, profile (recordOf w) a 1 < n) ∧ Compare n D.val (recordOf w)

abbrev Candidate (D : Lists n) := {w : Alphabet (rootsOf D.val) n // Keep D w}

def wordList (p : Candidate D) : Lists n := ⟨recordOf p.val,by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    ((admissible_size D.property.1).trans D.property.2.le)
  obtain ⟨hv,hs,he⟩ := (record_iff hn).mp ⟨p.val,rfl⟩
  refine ⟨⟨hv,fun t ↦ ?_⟩,he⟩
  rw [he]
  by_cases ht : t ∈ rootsOf D.val
  · exact p.property.1 t ht
  rw [profile_off (fun h ↦ ht (hs h))]
  exact hn⟩

def point (D : Lists n) (p : Candidate D) : regularBelow D.point :=
  ⟨(wordList p).point,(compare_iff D.represents (wordList p).represents).mp p.property.2,
    (wordList p).represents.regular⟩

theorem point_rep (p : Candidate D) : Represents (recordOf p.val) (point D p).val :=
  (wordList p).represents

theorem point_onto (D : Lists n) : Function.Surjective (point D) := by
  intro y
  obtain ⟨w,hw⟩ := represented_word D.represents y.property
  have hp : Keep D w := ⟨fun a _ ↦ (hw.properties.1.2 a).trans_eq hw.properties.2,
    (compare_iff D.represents hw).mpr y.property.1⟩
  exact ⟨⟨w,hp⟩,Subtype.ext ((point_rep ⟨w,hp⟩).unique hw)⟩

end FiniteHilbert.Segre.Collision
