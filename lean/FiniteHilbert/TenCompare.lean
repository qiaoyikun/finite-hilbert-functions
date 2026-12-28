import FiniteHilbert.TenUpper

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

open Fixed FiniteHilbert.Ternary

variable {p k m n : ℕ}


def Same (k : ℕ) (D E : Data) := D.p = E.p ∧ flags k D = flags k E

variable {D E G : Data}

theorem Same.symm (h : Same k D E) : Same k E D := ⟨h.1.symm,h.2.symm⟩
theorem Same.trans (h : Same k D E) (h' : Same k E G) : Same k D G :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem Same.below (h : Same k D E) : Below k D E := by
  rw [Below,h.1,h.2]
  simp [Flags.implies]

theorem flags_eq {P Q : Flags} (h : P.implies Q) (h' : Q.implies P) : P = Q := by
  cases P
  cases Q
  rcases h with ⟨a,b,c,d,e,f⟩
  rcases h' with ⟨a',b',c',d',e',f'⟩
  congr 1 <;> apply propext <;> constructor <;> assumption

theorem same_of_orbit {B : Frame k m} (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : law B E ∈ lawOrbit (law B D)) : Same k D E := by
  have h₁ := necessary hk hD hE (.of_orbit h)
  have h₂ := necessary hk hE hD (.of_orbit (lawOrbit_symm h))
  exact ⟨le_antisymm h₁.1 h₂.1,flags_eq h₁.2 h₂.2⟩

theorem code_eq {x y : (layers n).V} (h : Same (n+3) (code n x) (code n y)) : x = y :=
  le_antisymm ((code_order n y x).mp h.symm.below) ((code_order n x y).mp h.below)

variable (B : FrameAt n) (hn : (n+2)%3 ≠ 1)

def table (x : (layers n).V) : Locus (F n) := ⟨law B (code n x),mem _ B (valid n x).1⟩

theorem distinct : Function.Injective (fun x ↦ ofLaw (table B x)) := by
  intro x y h
  exact code_eq (same_of_orbit (B := B) (by omega) (valid n x) (valid n y)
    ((ofLaw_eq_iff _ _).mp h))

include hn

theorem cover (b : Locus (F n)) :
    ∃ x : (layers n).V, b.val ∈ lawOrbit (law B (code n x)) := by
  obtain ⟨g⟩ := Normal.injection hn
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (g.injective.comp (distinct B)) (g (ofLaw b))
  exact ⟨x,(ofLaw_eq_iff _ _).mp (g.injective hx)⟩

/-- The tests are complete isomorphism invariants for all the tables
with the prescribed orders, including non-normalized coefficients. -/
theorem orbit_iff (hD : Valid (n+3) D) (hE : Valid (n+3) E) :
    law B E ∈ lawOrbit (law B D) ↔ Same (n+3) D E := by
  refine ⟨same_of_orbit (by omega) hD hE,fun h ↦ ?_⟩
  obtain ⟨x,hx⟩ := cover B hn ⟨_,mem D B hD.1⟩
  obtain ⟨y,hy⟩ := cover B hn ⟨_,mem E B hE.1⟩
  have h₁ := same_of_orbit (B := B) (by omega) (valid n x) hD hx
  have h₂ := same_of_orbit (B := B) (by omega) (valid n y) hE hy
  have he := code_eq ((h₁.trans h).trans h₂.symm)
  subst y
  rw [lawOrbit_eq hx]
  exact hy

end FiniteHilbert.Ten
