import FiniteHilbert.SegreBinary

/-! Simple spectra, their admissibility and separation from the twelve discrete classes. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {u v : Vec 4}

theorem distinct_score (hu : Function.Injective u) : score (singles u) = (4,4) := by
  change score [(u 0,1),(u 1,1),(u 2,1),(u 3,1)] = _
  norm_num [hu.eq_iff,Fin.ext_iff]

theorem singles_size (u : Vec 4) : size (singles u) = 4 := rfl

theorem singles_admissible (hu : Function.Injective u) : Admissible (singles u) := by
  change Admissible [(u 0,1),(u 1,1),(u 2,1),(u 3,1)]
  refine ⟨by simp,fun t ↦ ?_⟩
  by_cases he : u 0 = t
  · subst t
    norm_num [hu.eq_iff,Fin.ext_iff]
  simp [he]
  split_ifs <;> omega

def simpleList (hu : Function.Injective u) : Lists 4 :=
  ⟨singles u,singles_admissible hu,singles_size u⟩

def simple (hu : Function.Injective u) : Classes [1,4,2] := (simpleList hu).point

theorem simple_represents (hu : Function.Injective u) : Represents (singles u) (simple hu) :=
  (simpleList hu).represents

theorem simple_ne (hu : Function.Injective u) (i : Fin 12) : simple hu ≠ discrete i := by
  intro he
  have h := (((simple_represents hu).eq_iff (table_represents i)).mp he).score_eq
  rw [distinct_score hu,table_score] at h
  exact repeated_score i (congrArg Prod.snd h.symm)

theorem simple_eq {H : HF} (D : BinaryForms.Diagram H 4)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    simple hu = simple hv ↔ D.map u = D.map v :=
  ((simple_represents hu).eq_iff (simple_represents hv)).trans (binary_eq D hu)

theorem regular_cases (a : Classes [1,4,2]) :
    a ∉ SingularPencil.locus 4 ↔ (∃ i, a = discrete i) ∨
      ∃ (u : Vec 4) (hu : Function.Injective u), a = simple hu := by
  rw [regular_iff]
  constructor
  · rintro ⟨L,hL⟩
    rcases exhaustive hL.properties.1 hL.properties.2 with ⟨i,h⟩|⟨u,hu,rfl⟩
    · exact .inl ⟨i,(hL.eq_iff (table_represents i)).mpr h⟩
    exact .inr ⟨u,hu,hL.unique (simple_represents hu)⟩
  rintro (⟨i,rfl⟩|⟨u,hu,rfl⟩)
  · exact ⟨_,table_represents i⟩
  exact ⟨_,simple_represents hu⟩

end FiniteHilbert.Segre.Four
