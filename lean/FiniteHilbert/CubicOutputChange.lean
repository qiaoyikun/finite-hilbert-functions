import FiniteHilbert.SignedRank
import FiniteHilbert.SignedLeading

/-!
# Equal nonzero Plücker coordinates give an output change with determinant one
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {r s r' s' : Four}

theorem solve_row {r s t : Four} {i j : Fin 4} (h : minor r s i j ≠ 0)
    (ht : ∀ k, t.entry k * minor r s i j =
      t.entry i * minor r s k j + t.entry j * minor r s i k) :
    ∃ a b, Four.combine a b r s = t := by
  refine ⟨(t.entry i*s.entry j - t.entry j*s.entry i)/minor r s i j,
    (t.entry j*r.entry i - t.entry i*r.entry j)/minor r s i j,?_⟩
  have he (k : Fin 4) :
      (t.entry i*s.entry j - t.entry j*s.entry i)/minor r s i j * r.entry k +
      (t.entry j*r.entry i - t.entry i*r.entry j)/minor r s i j * s.entry k = t.entry k := by
    field_simp
    have hk := ht k
    simp only [minor,bracket] at hk ⊢
    linear_combination -hk
  exact Four.ext (he 0) (he 1) (he 2) (he 3)

theorem combine_minor (r s : Four) (a b c d : ℂ) (i j : Fin 4) :
    minor (Four.combine a b r s) (Four.combine c d r s) i j =
      (a*d-b*c)*minor r s i j := by
  have he (x y : ℂ) (k : Fin 4) :
      (Four.combine x y r s).entry k = x*r.entry k + y*s.entry k := by
    fin_cases k <;> rfl
  simp only [minor,bracket,he]
  ring

theorem change_rows (h : FullRank r s) (he : tag r s = tag r' s') :
    ∃ a b c d : ℂ, a*d-b*c = 1 ∧ Four.combine a b r s = r' ∧ Four.combine c d r s = s' := by
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨a,b,hab⟩ := solve_row (t := r') hij (by
    intro k
    simp only [tag_eq he]
    simp only [minor,bracket]
    ring)
  obtain ⟨c,d,hcd⟩ := solve_row (t := s') hij (by
    intro k
    simp only [tag_eq he]
    simp only [minor,bracket]
    ring)
  refine ⟨a,b,c,d,?_,hab,hcd⟩
  apply mul_right_cancel₀ hij
  rw [one_mul,← combine_minor,hab,hcd,tag_eq he]

theorem Frame.change (ha : HasHilbert A H) (hf : Frame A f g) (h : a*d-b*c = 1) :
    Frame A (a • f + b • g) (c • f + d • g) := by
  apply frame_of_onto ha
  intro u v
  obtain ⟨z,hz,hf,hg⟩ := hf.onto (d*u-b*v) (a*v-c*u)
  refine ⟨z,hz,?_,?_⟩ <;> simp [hf,hg]
  · linear_combination u*h
  · linear_combination v*h

theorem read_combine (f g : Dual ℂ A.carrier) (x y : A.carrier) (a b : ℂ) :
    read (A := A) (a • f + b • g) x y =
      Four.combine a b (read (A := A) f x y) (read (A := A) g x y) := by
  ext <;> simp [read,Four.combine]

def HasRows (A : LocalModel) (r s : Four) : Prop :=
  ∃ x y f g, Gen A x y ∧ Frame A f g ∧ read (A := A) f x y = r ∧ read (A := A) g x y = s

theorem rows_iff (ha : HasHilbert A H) : HasRows A r s ↔ Has A (tag r s) := by
  constructor
  · rintro ⟨x,y,f,g,hg,hf,rfl,rfl⟩
    exact ⟨x,y,f,g,hg,hf,rfl⟩
  intro h
  have hp := h.valid ha
  obtain ⟨x,y,f,g,hg,hf,he⟩ := h
  obtain ⟨a,b,c,d,hd,hab,hcd⟩ := change_rows ((full_iff _ _).mpr (he.symm ▸ hp.1)) he
  exact ⟨x,y,_,_,hg,hf.change ha hd,(read_combine _ _ _ _ _ _).trans hab,
    (read_combine _ _ _ _ _ _).trans hcd⟩

end FiniteHilbert.BinaryPencil
