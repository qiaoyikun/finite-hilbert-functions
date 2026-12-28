import FiniteHilbert.SevenClean

/-! Interpreting the companion's R, D and O presentations in the common word table. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

open Binary Ternary
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d q : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

def rowR (b c : ℂ) : Data := ⟨0,1,0,b,0,0,c⟩
def rowD (d b c : ℂ) : Data := ⟨1,0,0,b,0,c,d⟩
def rowO (a q c : ℂ) : Data := ⟨a,0,1,q,0,c,0⟩

theorem presR (h : Binary.Seven.R A e b c) (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e) :
    Pres A e (rowR b c) := by
  obtain ⟨x,y,g,h1,h2⟩ := h
  refine ⟨x,y,x*y^2,g,hn,?_,?_,?_,?_,?_⟩
  · linear_combination x*h1
  · simpa [rowR] using h1
  · simp [rowR]
  · simpa [rowR,Algebra.smul_def] using h2
  simp only [rowR,Algebra.smul_def]
  linear_combination Binary.Seven.times g hn he h2

theorem presD (h : Binary.Seven.D A e d b c) (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e) :
    Pres A e (rowD d b c) := by
  obtain ⟨x,y,g,h1,h2,h3⟩ := h
  refine ⟨x,y,x^2*y,g,hn,h1,?_,?_,?_,?_⟩
  · simp [rowD]
  · simpa [rowD,Algebra.smul_def] using h3
  · simpa [rowD,Algebra.smul_def] using h2
  simp only [rowD,Algebra.smul_def]
  linear_combination Binary.Seven.times g hn he h3

theorem presO (h : Binary.Seven.O A e a q (a*q) c) (hn : maximal A^(e+1) = ⊥) :
    Pres A e (rowO a q c) := by
  obtain ⟨x,y,g,h1,h2,h3,h4⟩ := h
  refine ⟨x,y,y^3,g,hn,?_,?_,?_,?_,?_⟩
  · linear_combination x*h1+φ a*h2
  · simpa [rowO,Algebra.smul_def] using h1
  · simpa [rowO,Algebra.smul_def] using h4
  · simp [rowO]
  simpa [rowO,Algebra.smul_def,← pow_succ] using h3

def rep (i : Fin 14) : Data :=
  match i.val with
  | 0 => rowO 1 1 0
  | 1 => rowO 0 1 0
  | 2 => rowR 1 0
  | 3 => rowO 1 0 1
  | 4 => rowO 0 0 1
  | 5 => rowR 0 1
  | 6 => rowO 1 0 0
  | 7 => rowD 1 1 0
  | 8 => rowO 0 0 0
  | 9 => rowR 0 0
  | 10 => rowD 1 0 0
  | 11 => rowD 0 1 0
  | 12 => rowD 0 0 1
  | _ => rowD 0 0 0

theorem valid_rep (i : Fin 14) : Valid (rep i) := by
  fin_cases i <;> simp [rep,Valid,rowO,rowR,rowD]

def Listed (A : LocalModel) (e : ℕ) :=
  ∃ i : Fin 14, (e = 5 → i ≠ 11) ∧ Pres A e (rep i)

theorem listedR (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e)
    (hb : Bit b) (hc : Bit c) (h : Binary.Seven.R A e b c) : Listed A e := by
  rcases hb with rfl|rfl
  · rcases hc with rfl|rfl
    · exact ⟨9,fun _ ↦ by decide,presR h hn he⟩
    exact ⟨5,fun _ ↦ by decide,presR h hn he⟩
  exact ⟨2,fun _ ↦ by decide,presR (cleanR h hn he) hn he⟩

theorem listedD (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e)
    (hd : Bit d) (hb : Bit b) (hc : Bit c) (h : Binary.Seven.D A e d b c) : Listed A e := by
  rcases hb with rfl|rfl
  · rcases hd with rfl|rfl <;> rcases hc with rfl|rfl
    · exact ⟨13,fun _ ↦ by decide,presD h hn he⟩
    · exact ⟨12,fun _ ↦ by decide,presD h hn he⟩
    · exact ⟨10,fun _ ↦ by decide,presD h hn he⟩
    exact ⟨10,fun _ ↦ by decide,presD (cleanD h hn he) hn he⟩
  have hh := h.clean hn he one_ne_zero
  rcases hd with rfl|rfl
  · by_cases h5 : e = 5
    · subst e
      exact ⟨7,fun _ ↦ by decide,presD (shortD hh hn) hn he⟩
    exact ⟨11,fun h ↦ (h5 h).elim,presD hh hn he⟩
  exact ⟨7,fun _ ↦ by decide,presD hh hn he⟩

theorem listedO (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e)
    (ha : Bit a) (hq : Bit q) (hc : Bit c) (h : Binary.Seven.O A e a q (a*q) c) :
    Listed A e := by
  rcases hq with rfl|rfl
  · rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact ⟨8,fun _ ↦ by decide,presO h hn⟩
    · exact ⟨4,fun _ ↦ by decide,presO h hn⟩
    · exact ⟨6,fun _ ↦ by decide,presO h hn⟩
    exact ⟨3,fun _ ↦ by decide,presO h hn⟩
  rcases ha with rfl|rfl
  · have h' : Binary.Seven.O A e 0 1 (0*1) 0 := by
      rcases hc with rfl|rfl
      · exact h
      simpa using cleanC (by simpa using h) hn he
    exact ⟨1,fun _ ↦ by decide,presO h' hn⟩
  exact ⟨0,fun _ ↦ by decide,presO (h.clean hn he (by norm_num)) hn⟩

end FiniteHilbert.Seven
