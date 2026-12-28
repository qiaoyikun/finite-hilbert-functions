import FiniteHilbert.MarkPartners
import FiniteHilbert.MarkedDescent

/-! With at most four support points a multiplicity always singles out one marked class. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Marked

open scoped Classical
variable {d : ℕ} {u v : Vec d} {i j k l : Fin d}

theorem whole_block (h : ∀ j, mult u j = mult u i → vector u j = vector u i) :
    vectors u (· = mult u i) = {vector u i} := by
  ext x
  rw [mem_vectors,Finset.mem_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact h j hj
  rintro rfl
  exact ⟨i,rfl,rfl⟩

theorem singleton_of_four (hd : 0 < d) (hs : distinct u ≤ 4) :
    ∃ i, vectors u (· = mult u i) = {vector u i} := by
  by_cases h : Partners u
  · exact ⟨⟨0,hd⟩,whole_block (fun _ he ↦ transitive_four hs h he)⟩
  unfold Partners at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,whole_block fun j he ↦ same_point (by_contra fun hn ↦ hi j (Ne.symm hn) he.symm)⟩

theorem partners_of_all (hd : 1 < d) (hs : distinct u = d) : Partners u := by
  have he : (Finset.univ.image u).card = (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact hs
  have hinj : Function.Injective u := fun _ _ h ↦
    Finset.card_image_iff.mp he (Finset.mem_univ _) (Finset.mem_univ _) h
  have hm (i) : mult u i = 1 := by
    have e : block u i = {i} := by
      ext k
      rw [mem_block,Finset.mem_singleton,hinj.eq_iff]
    rw [mult,e,Finset.card_singleton]
  letI : Nontrivial (Fin d) := ⟨⟨⟨0,by omega⟩,⟨1,hd⟩,fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨j,hinj.ne hj.symm,(hm i).trans (hm j).symm⟩

theorem singleton_low (hd : d ≤ 4) (i : Fin d) :
    vectors u (· = mult u i) = {vector u i} := by
  by_cases hs : distinct u ≤ 3
  · exact whole_block fun _ he ↦ transitive_three hs he
  have h := distinct_le u
  exact whole_block fun _ he ↦ transitive_four (h.trans hd)
    (partners_of_all (by omega) (by omega)) he

open Parameters Descent

theorem four_forms (hd : 2 ≤ d) (k : Subfield ℂ) (hs : distinct u ≤ 4) :
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) := by
  obtain ⟨i,hi⟩ := singleton_of_four (by omega) hs
  exact (descends hd k (P := (· = mult u i)) (i := i) rfl hi).2

end FiniteHilbert.BinaryForms.Marked
