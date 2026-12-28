import FiniteHilbert.BinaryLevels
import FiniteHilbert.UniformSteps

/-!
# The grading and lengths of every maximal chain
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

def index (a : Classes (two L)) := level h a - 1

theorem index_strict : StrictMono (index h) := by
  intro a b hab
  have he := level_mono h hab
  have hp : 0 < level h a := lt_min (by decide) (distinct_pos (deg_pos L) _)
  unfold index
  omega

theorem steps : UnitSteps (index h) := by
  intro a b hab
  obtain ⟨u,rfl⟩ := algebra_surjective h a
  obtain ⟨v,rfl⟩ := algebra_surjective h b
  simp only [index,level_algebra]
  rcases (covers h).mp hab with ⟨hv,hu⟩|⟨hv,hu,_⟩ <;> omega

theorem index_min (a) (ha : IsMin a) : index h a = 0 := by
  rw [(minimal_iff h a).mp ha,index,P,level_algebra,pure_count (deg_pos L)]
  rfl

theorem index_max (a) (ha : IsMax a) : index h a = min 3 (deg L)-1 := by
  obtain ⟨u,rfl⟩ := algebra_surjective h a
  rw [index,level_algebra,(maximal_iff h).mp ha]

def grading : GradeMinOrder ℕ (Classes (two L)) :=
  (steps h).grading (index_strict h) (index_min h)

include h in
theorem length_eq {n} (hn : HasLength (Classes (two L)) n) : n = min 3 (deg L) - 1 :=
  (steps h).length_eq (index_min h) (index_max h) hn

include h in
theorem flag_size (s : Flag (Classes (two L))) :
    (s : Set (Classes (two L))).ncard = min 3 (deg L) := by
  haveI : Nonempty (Classes (two L)) := ⟨P h⟩
  rw [(steps h).flag_size (index_min h) (index_max h) s]
  have := deg_pos L
  omega

end FiniteHilbert.BinaryForms
