import FiniteHilbert.WordBasis
import HilbertModality.TenFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten


/- Two strings of length k, with one extra generator z. Two adjacent
pure powers in the square relation suffice for the arcs between layers. -/

structure Data where
  p : ℕ
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  l : ℂ
  m : ℂ

def Valid (k : ℕ) (D : Data) := 2 ≤ D.p ∧ D.p ≤ k ∧ (D.p < k → D.a ≠ 0)

def Data.quad (D : Data) : ℂ := if D.p = 2 then D.a else 0

abbrev Key (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Unit
abbrev Frame (k m : ℕ) := Basis (Key k) ℂ (Vec m)
abbrev F := Ternary.Ten.F
abbrev FrameAt (n : ℕ) := Frame (n+3) (radicalDim (F n))

theorem basis (n : ℕ) : Nonempty (FrameAt n) := by
  refine ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq ?_).symm⟩
  simp [Key,radicalDim,F,Ternary.Ten.F,block,List.sum_replicate]
  omega

variable {k m i j n : ℕ} (B : Frame k m) (D : Data)

def P (i : ℕ) := if h : 0 < i ∧ i ≤ k then B (.inl (.inl ⟨i-1,by omega⟩)) else 0
def Y (i : ℕ) := if h : 0 < i ∧ i ≤ k then B (.inl (.inr ⟨i-1,by omega⟩)) else 0
abbrev Z := B (.inr ())

theorem P_fin (i : Fin k) : P B (i.val+1) = B (.inl (.inl i)) := by
  rw [P,dif_pos ⟨by omega,i.isLt⟩];rfl

theorem Y_fin (i : Fin k) : Y B (i.val+1) = B (.inl (.inr i)) := by
  rw [Y,dif_pos ⟨by omega,i.isLt⟩];rfl

theorem P_zero (hi : k < i) : P B i = 0 := dif_neg (by omega)
theorem Y_zero (hi : k < i) : Y B i = 0 := dif_neg (by omega)

abbrev Pair := ℂ × ℂ

def V (i : ℕ) (p : Pair) := p.1 • P B i + p.2 • Y B i
abbrev T := V B k

def Data.M (D : Data) : Pair := (D.m,D.l)
def Data.N (D : Data) : Pair := (D.d,D.c)

def square (i : ℕ) := D.a • P B (i+D.p) + D.b • P B (i+D.p+1)

def entry : Key k → Key k → Vec m
  | .inl (.inl i), .inl (.inl j) => P B (i.val+1+(j.val+1))
  | .inl (.inl i), .inl (.inr j) | .inl (.inr i), .inl (.inl j) =>
      Y B (i.val+1+(j.val+1))
  | .inl (.inr i), .inl (.inr j) => square B D (i.val+j.val)
  | .inl (.inr i), .inr _ | .inr _, .inl (.inr i) => if i.val = 0 then T B D.N else 0
  | .inr _, .inr _ => T B D.M
  | _, _ => 0

def law := Words.table B (entry B D)
local notation "μ" => law B D

theorem on_basis (i j : Key k) : μ (B i) (B j) = entry B D i j := Words.table_apply _ _ _ _

theorem comm (u v : Vec m) : μ u v = μ v u := by
  apply Words.comm B _ _ _
  rintro ((i|i)|i) ((j|j)|j) <;> simp only [on_basis,entry] <;> rw [Nat.add_comm]

theorem pp (hi : 0 < i) (hj : 0 < j) : μ (P B i) (P B j) = P B (i+j) := by
  by_cases h : k < i
  · rw [P_zero B h,map_zero,LinearMap.zero_apply,P_zero B (by omega)]
  by_cases h' : k < j
  · rw [P_zero B h',map_zero,P_zero B (by omega)]
  rw [P,dif_pos ⟨hi,by omega⟩,P,dif_pos ⟨hj,by omega⟩,on_basis,entry,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem py (hi : 0 < i) (hj : 0 < j) : μ (P B i) (Y B j) = Y B (i+j) := by
  by_cases h : k < i
  · rw [P_zero B h,map_zero,LinearMap.zero_apply,Y_zero B (by omega)]
  by_cases h' : k < j
  · rw [Y_zero B h',map_zero,Y_zero B (by omega)]
  rw [P,dif_pos ⟨hi,by omega⟩,Y,dif_pos ⟨hj,by omega⟩,on_basis,entry,
    Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem yp (hi : 0 < i) (hj : 0 < j) : μ (Y B i) (P B j) = Y B (i+j) := by
  rw [comm,py B D hj hi,Nat.add_comm]

theorem yy (hp : 2 ≤ D.p) (hi : 0 < i) (hj : 0 < j) :
    μ (Y B i) (Y B j) = square B D (i-1+(j-1)) := by
  by_cases h : k < i ∨ k < j
  · rw [square,P_zero B (by omega),P_zero B (by omega)]
    rcases h with h|h <;> simp [Y_zero B h]
  rw [Y,dif_pos ⟨hi,by omega⟩,Y,dif_pos ⟨hj,by omega⟩,on_basis,entry]

theorem pz (i : ℕ) : μ (P B i) (Z B) = 0 := by
  rw [P]
  split
  · exact on_basis _ _ _ _
  rw [map_zero,LinearMap.zero_apply]

theorem yz (hk : 3 ≤ k) (i : ℕ) : μ (Y B i) (Z B) = if i = 1 then T B D.N else 0 := by
  rw [Y]
  split
  · simp only [Z,on_basis,entry,show i-1 = 0 ↔ i = 1 by omega]
  rw [map_zero,LinearMap.zero_apply,if_neg (by omega)]

theorem zz : μ (Z B) (Z B) = T B D.M := on_basis _ _ _ _

end FiniteHilbert.Ten
