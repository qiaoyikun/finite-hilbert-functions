import FiniteHilbert.AtomTargets

/-!
# Splitting a binary diagram into its three levels
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

variable {x y : S} {I : Finset ℕ}

theorem no_hit_bot (hd : 0 < d) (j : ℕ) : ¬ hits h (bottom hd h) j := by
  rintro ⟨hj,ha⟩
  exact ha.lt.not_ge (atom_arrow h hd hj).lt.le

theorem no_hit_atom (hd : 0 < d) (hi : Valid d i) (j : ℕ) :
    ¬ hits h (atom h hi) j := by
  rintro ⟨hj,ha⟩
  exact (atom_arrow h hd hi).2 (atom_arrow h hd hj).lt ha.lt

theorem source_max (hx : x ∈ exactSet h J) : IsMax x := by
  obtain ⟨u,hu,hs,_⟩ := (exact_iff h x).mp hx
  have hm : IsMax x.val := by
    rw [← hu,D.maximal]
    have := distinct_le u
    omega
  exact fun y hy ↦ hm (show x.val ≤ y.val from hy)

theorem atom_lt_source (hi : Valid d i) (hx : x ∈ exactSet h J) :
    atom h hi < x ↔ i ∈ J := by
  refine ⟨fun ht ↦ ?_,fun hm ↦ ?_⟩
  · obtain ⟨u,hu,hs,_⟩ := (exact_iff h x).mp hx
    apply (hx.2 i).mp
    refine ⟨hi,?_⟩
    have hd : 0 < d := by unfold Valid at hi; omega
    rw [D.induced_arrow hd h.split,← hu]
    have hlt : D.twoPoint i < D.map u := by rw [hu]; exact ht
    rcases (D.order u (pair d i)).mp hlt.le with he | ho | ⟨_,hm⟩
    · exact (hlt.ne he.symm).elim
    · have := pair_count hi; omega
    exact (D.arrow u (pair d i)).mpr (.inr ⟨hs,pair_count hi,hm⟩)
  obtain ⟨_,ha⟩ := (hx.2 i).mpr hm
  exact ha.lt

theorem exact_unique (hx : x ∈ exactSet h I) (hy : x ∈ exactSet h J) : I = J :=
  Finset.ext fun i ↦ (hx.2 i).symm.trans (hy.2 i)

theorem disjunction (hd : 0 < d) (x : S) :
    x = bottom hd h ∨ (∃ i, ∃ hi : Valid d i, x = atom h hi) ∨
      ∃ J, x ∈ exactSet h J := by
  obtain ⟨u,hu⟩ := D.onto x.val
  have hs := distinct_pos hd u
  rcases lt_trichotomy (distinct u) 2 with ht|ht|ht
  · exact .inl (Subtype.ext (hu.symm.trans ((D.one_iff hd u).mpr (by omega))))
  · refine .inr (.inl (exists_atom h hd ?_))
    rw [D.induced_arrow hd h.split,← hu]
    exact (D.arrow_one hd u).mpr ht
  exact .inr (.inr ⟨_,(exact_iff h x).mpr ⟨u,hu,ht,rfl⟩⟩)

end FiniteHilbert.BinaryForms.Common
