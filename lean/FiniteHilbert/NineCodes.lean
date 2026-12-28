import FiniteHilbert.NineModels

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary Ternary.Nine
variable {A : LocalModel} {e s : ℕ} {a b c d l f g j p : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

/-- D has a double root in the cubic case. In longer tails its transverse Q vanishes. -/
def double (e : ℕ) (j : ℂ) : Data :=
  if e = 3 then ⟨-1,0,-2,0,0,0,0,j,1⟩ else ⟨1,0,0,0,0,0,0,j,1⟩

/-- R₂ S₁ R₁ A₂ D₁ S₀ R₀ A₁ B₂ D₀ A₀ Cg B₁ Ch B₀ Ct Ca C₀. -/
def rep (e : ℕ) (i : Fin 18) : Data :=
  match i.val with
  | 0 => ⟨0,0,0,1,0,1,0,1,0⟩
  | 1 => ⟨0,0,1,0,0,0,0,1,1⟩
  | 2 => ⟨0,0,0,1,0,1,0,0,0⟩
  | 3 => ⟨0,1,1,0,0,0,0,1,0⟩
  | 4 => double e 1
  | 5 => ⟨0,0,1,0,0,0,0,0,1⟩
  | 6 => ⟨0,0,0,1,0,0,0,0,0⟩
  | 7 => ⟨0,1,1,0,0,0,1,0,0⟩
  | 8 => ⟨0,0,1,0,0,0,0,1,0⟩
  | 9 => double e 0
  | 10 => ⟨0,1,1,0,0,0,0,0,0⟩
  | 11 => ⟨1,0,0,0,0,1,0,1,0⟩
  | 12 => ⟨0,0,1,0,0,0,1,0,0⟩
  | 13 => ⟨1,0,0,0,0,0,0,1,0⟩
  | 14 => ⟨0,0,1,0,0,0,0,0,0⟩
  | 15 => ⟨1,0,0,0,0,0,1,0,0⟩
  | 16 => ⟨1,0,0,0,0,1,0,0,0⟩
  | _ => ⟨1,0,0,0,0,0,0,0,0⟩

theorem valid_rep (e : ℕ) (i : Fin 18) : Valid (rep e i) := by
  fin_cases i <;> simp [rep,Valid] <;> unfold double <;> split <;> norm_num

def Listed (A : LocalModel) (e : ℕ) := ∃ i, Pres A e (rep e i)

def Almost (A : LocalModel) (e : ℕ) :=
  Listed A e ∨ ∃ f g j p, Pres A e ⟨0,0,0,0,0,f,g,j,p⟩

/-- With zero leading form the square has dimension at most e−1 instead of e. -/
theorem exclude (ha : HasHilbert A (F s)) (h : Pres A (s+3) ⟨0,0,0,0,0,f,g,j,p⟩) :
    False := by
  obtain ⟨B⟩ := basis s
  let D : Data := ⟨0,0,0,0,0,f,g,j,p⟩
  have hm : law B D ∈ HilbertModality.X (F s) := (h.models (by omega) B ha).mem_X ha
  let v := fun i : Fin (s+2) ↦ P B (i.val+2)
  let U := Submodule.span ℂ (Set.range v)
  have hp (i : ℕ) (hi : 2 ≤ i) : P B i ∈ U := by
    by_cases hl : i ≤ s+3
    · exact Submodule.subset_span ⟨⟨i-2,by omega⟩,by simp [v,Nat.sub_add_cancel hi]⟩
    rw [P_stop B (by omega)]
    exact Submodule.zero_mem _
  have step (i j : Key (s+3)) : law B D (B i) (B j) ∈ U := by
    rw [law_basis]
    rcases i with i|i <;> rcases j with j|j <;> rw [entry]
    · exact hp _ (by omega)
    · cases j <;> simp [mixed,first,D]
    · cases i <;> simp [mixed,first,D]
    cases i <;> cases j <;> simp [prod,D,X] <;>
      first | exact hp _ (by omega) | exact U.smul_mem _ (hp _ (by omega))
  have le : powerFromOne (law B D) 1 ≤ U := by
    rw [powerFromOne,Submodule.span_le]
    rintro _ ⟨x,y,_,rfl⟩
    rw [SetLike.mem_coe,← B.sum_repr x,← B.sum_repr y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    repeat' first | apply Submodule.sum_mem;intro i hi | apply Submodule.smul_mem | exact step _ _
  have ht : finrank ℂ U ≤ Fintype.card (Fin (s+2)) := finrank_range_le_card v
  have he := (Submodule.finrank_mono le).trans ht
  rw [hm.2.2.2.2 1 (by simp [lastDegree,F,Ternary.Nine.F,block])] at he
  simp [F,Ternary.Nine.F,block,List.sum_replicate] at he
  omega

theorem Almost.listed (ha : HasHilbert A (F s)) (h : Almost A (s+3)) : Listed A (s+3) := by
  rcases h with h|⟨_,_,_,_,h⟩
  · exact h
  exact (exclude ha h).elim

end FiniteHilbert.Nine
