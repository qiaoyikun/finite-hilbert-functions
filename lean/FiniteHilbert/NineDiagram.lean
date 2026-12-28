import FiniteHilbert.NineArcs

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2400 in
theorem families (e : ℕ) (i j : Fin 18) (h : j ∈ Fixed.f9tail.children i) :
    Family e i j := by
  have hc : ∀ p q, q ∈ Fixed.f9tail.children p →
    p = 0 ∧ q = 2 ∨ p = 0 ∧ q = 3 ∨ p = 1 ∧ q = 4 ∨
    p = 1 ∧ q = 5 ∨ p = 1 ∧ q = 8 ∨ p = 2 ∧ q = 6 ∨
    p = 2 ∧ q = 7 ∨ p = 3 ∧ q = 7 ∨ p = 3 ∧ q = 8 ∨
    p = 4 ∧ q = 9 ∨ p = 4 ∧ q = 11 ∨ p = 5 ∧ q = 9 ∨
    p = 5 ∧ q = 12 ∨ p = 6 ∧ q = 10 ∨ p = 6 ∧ q = 11 ∨
    p = 7 ∧ q = 10 ∨ p = 7 ∧ q = 11 ∨ p = 7 ∧ q = 12 ∨
    p = 8 ∧ q = 11 ∨ p = 8 ∧ q = 12 ∨ p = 9 ∧ q = 15 ∨
    p = 10 ∧ q = 13 ∨ p = 10 ∧ q = 14 ∨ p = 11 ∧ q = 13 ∨
    p = 11 ∧ q = 15 ∨ p = 12 ∧ q = 14 ∨ p = 12 ∧ q = 15 ∨
    p = 13 ∧ q = 16 ∨ p = 14 ∧ q = 16 ∨ p = 15 ∧ q = 16 ∨
    p = 16 ∧ q = 17 := by decide
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩
  · exact R2_R1 e
  · exact R2_A2 e
  · by_cases he : e = 3
    · exact S1_D1_cubic e he
    exact S1_D1_long e he
  · exact S1_S0 e
  · exact S1_B2 e
  · exact R1_R0 e
  · exact R1_A1 e
  · exact A2_A1 e
  · exact A2_B2 e
  · by_cases he : e = 3
    · exact D1_D0_cubic e he
    exact D1_D0_long e he
  · by_cases he : e = 3
    · exact D1_Cg_cubic e he
    exact D1_Cg_long e he
  · by_cases he : e = 3
    · exact S0_D0_cubic e he
    exact S0_D0_long e he
  · exact S0_B1 e
  · exact R0_A0 e
  · exact R0_Cg e
  · exact A1_A0 e
  · exact A1_Cg e
  · exact A1_B1 e
  · exact B2_Cg e
  · exact B2_B1 e
  · by_cases he : e = 3
    · exact D0_Ct_cubic e he
    exact D0_Ct_long e he
  · exact A0_Ch e
  · exact A0_B0 e
  · exact Cg_Ch e
  · exact Cg_Ct e
  · exact B1_B0 e
  · exact B1_Ct e
  · exact Ch_Ca e
  · exact B0_Ca e
  · exact Ct_Ca e
  · exact Ca_C0 e

def diagram (s : ℕ) : Fixed.f9tail.Vertex ≃o Classes (F s) :=
  let B := (basis s).some
  Fixed.f9tail.diagram (table B) (fun i ↦ mem B (valid_rep _ i)) (cover B)
    (fun i j h ↦ arc B (families _ i j h)) (necessary B)

end FiniteHilbert.Nine
