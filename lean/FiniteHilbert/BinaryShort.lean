import FiniteHilbert.BinaryIncoming

/-!
# The two short chains directly from the root diagram

For d ≤ 3 there is only one possible two-root label, and at most
one source of the arrow to that label.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms.Diagram

variable {H : HF} {d : ℕ} (D : Diagram H d)

def short (i : Fin d) : Classes H :=
  if i.val = 0 then D.one else if i.val = 1 then D.twoPoint 1 else D.map (refinePair d 1)

theorem short_surj (hd : 2 ≤ d) (hs : d ≤ 3) : Function.Surjective D.short := by
  intro a
  obtain ⟨u,rfl⟩ := D.onto a
  have hp := distinct_pos (by omega : 0 < d) u
  have hl := distinct_le u
  have hk : Valid d 1 := ⟨le_rfl,by omega⟩
  by_cases h₁ : distinct u = 1
  · exact ⟨⟨0,by omega⟩,((D.one_iff (by omega) u).mpr h₁).symm⟩
  have hm : 1 ∈ sizes u := by
    let i : Fin d := ⟨0,by omega⟩
    have hi : minor u i ∈ sizes u := mem_sizes.mpr ⟨i,rfl⟩
    obtain ⟨h,h'⟩ := lower_labels (u := u) (by omega) hi
    have he : minor u i = 1 := by omega
    rwa [he] at hi
  by_cases h₂ : distinct u = 2
  · exact ⟨⟨1,by omega⟩,((D.two_iff hk _).mpr ⟨h₂,hm⟩).symm⟩
  have ha : D.map u ∈ {x | Arrow x (D.twoPoint 1)} :=
    (D.arrow_two hk u).mpr ⟨by omega,(size_iff hk.2).mp hm⟩
  rw [D.one_source hk (by omega),Set.mem_singleton_iff] at ha
  exact ⟨⟨2,by omega⟩,ha.symm⟩

theorem short_strict (hd : 2 ≤ d) (hs : d ≤ 3) : StrictMono D.short := by
  intro i j hij
  have hk : Valid d 1 := ⟨le_rfl,by omega⟩
  have hp : D.one < D.twoPoint 1 :=
    ((D.arrow_one (by omega) _).mpr (pair_count hk)).1
  by_cases hj : j.val = 1
  · have hi : i.val = 0 := by omega
    simpa [short,hi,hj] using hp
  have he : D.twoPoint 1 < D.map (refinePair d 1) :=
    ((D.arrow_two hk _).mpr ⟨refinePair_count (by omega) hk,
      (size_iff hk.2).mp (refinePair_size hk)⟩).1
  have hj' : j.val = 2 := by omega
  rcases (by omega : i.val = 0 ∨ i.val = 1) with hi|hi
  · simpa [short,hi,hj'] using hp.trans he
  simpa [short,hi,hj'] using he

def shortChain (hd : 2 ≤ d) (hs : d ≤ 3) : Fin d ≃o Classes H :=
  (D.short_strict hd hs).orderIsoOfSurjective D.short (D.short_surj hd hs)

end FiniteHilbert.BinaryForms.Diagram
