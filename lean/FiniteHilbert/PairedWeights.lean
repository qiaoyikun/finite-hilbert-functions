import FiniteHilbert.WeightMinimum
import FiniteHilbert.SmallMarkings

/-! Profiles with one marked class at each occurring multiplicity. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

theorem weight_unique (i : Fin d) : weightCount u (mult u i) = 1 ↔
    ∀ j, mult u j = mult u i → u j = u i := by
  rw [weightCount,Finset.card_eq_one]
  constructor
  · rintro ⟨a,ha⟩ j hj
    have he (l) (hl : mult u l = mult u i) : u l = a := by
      have h : u l ∈ Marked.marks u (· = mult u i) := Marked.mem_marks.mpr ⟨l,hl,rfl⟩
      exact Finset.mem_singleton.mp (ha ▸ h)
    exact (he j hj).trans (he i rfl).symm
  intro hi
  refine ⟨u i,?_⟩
  ext a
  rw [Finset.mem_singleton,Marked.mem_marks]
  exact ⟨fun ⟨j,hj,he⟩ ↦ he.symm.trans (hi j hj),fun he ↦ ⟨i,rfl,he.symm⟩⟩

theorem partners_iff : Marked.Partners u ↔ ∀ m, weightCount u m ≠ 1 := by
  constructor
  · intro hp m hm
    obtain ⟨i,rfl⟩ := (weightCount_pos (u := u) (m := m)).mp (by omega)
    obtain ⟨j,hj,h⟩ := hp i
    exact hj (((weight_unique i).mp hm j h.symm).symm)
  intro hp i
  by_contra hn
  apply hp (mult u i)
  exact (weight_unique i).mpr fun j hj ↦ by_contra fun h ↦ hn ⟨j,Ne.symm h,hj.symm⟩

def PairedOrSmall (u : Vec d) : Prop :=
  distinct u ≤ 3 ∨ distinct u = 4 ∧ Marked.Partners u

theorem SameProfile.paired (h : SameProfile u v) : PairedOrSmall u ↔ PairedOrSmall v := by
  simp only [PairedOrSmall,h.1,partners_iff,h.2]

theorem PairedOrSmall.single (hp : PairedOrSmall u) (i : Fin d) :
    Marked.vectors u (· = mult u i) = {Marked.vector u i} := by
  apply Marked.whole_block
  intro j hj
  rcases hp with hs | ⟨hs,h⟩
  · exact Marked.transitive_three hs hj
  · exact Marked.transitive_four hs.le h hj

end FiniteHilbert.BinaryForms
