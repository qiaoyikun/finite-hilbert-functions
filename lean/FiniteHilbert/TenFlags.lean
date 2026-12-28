import FiniteHilbert.TenTerminal
import FiniteHilbert.TenDigits
import FiniteHilbert.TenLayer
import FiniteHilbert.Layers

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten


open Fixed
open FiniteHilbert.Ternary

structure Flags where
  null : Prop
  aligned : Prop
  noSquare : Prop
  empty : Prop
  singular : Prop
  trivial : Prop

def Flags.implies (P Q : Flags) :=
  (P.null → Q.null) ∧ (P.aligned → Q.aligned) ∧ (P.noSquare → Q.noSquare) ∧
  (P.empty → Q.empty) ∧ (P.singular → Q.singular) ∧ (P.trivial → Q.trivial)

def flags (k : ℕ) (D : Data) : Flags :=
  ⟨D.null,D.aligned,D.M = 0,D.M = 0 ∧ D.N = 0,
    D.aligned ∨ (D.p = k ∧ D.det = 0),D.p = k ∧ D.trivial⟩

def Below (k : ℕ) (D E : Data) := D.p ≤ E.p ∧ (flags k D).implies (flags k E)

theorem necessary {k m : ℕ} {B : Frame k m} {D E : Data}
    (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates (law B D) (law B E)) : Below k D E := by
  have hp := layer_le hk hD hE h
  have he (hh : D.p = k) : E.p = k := by have := hE.2.1;omega
  exact ⟨hp,null_le hk hD hE h,aligned_le hk hD hE h,zero_M_le hk hD hE h,
    fun ⟨hm,hn⟩ ↦ ⟨zero_M_le hk hD hE h hm,zero_N_le hk hD hE h hm hn⟩,
    Or.imp (aligned_le hk hD hE h) (fun ⟨ha,hb⟩ ↦ ⟨he ha,det_le hk hD hE h ha (he ha) hb⟩),
    fun ⟨ha,hb⟩ ↦ ⟨he ha,trivial_le hk hD hE h ha (he ha) hb⟩⟩

/-- We label an ordinary vertex by the vertex of the last layer
reached by following the vertical arrows. -/
def signature (i : Fin 10) : Flags :=
  ⟨i ∉ [0,2],i ∈ [3,5,6,7,8,9],i ∈ [4,5,7,8,9],i ∈ [7,9],
    i ∈ [2,3,5,6,7,8,9],i ∈ [6,8,9]⟩

set_option maxHeartbeats 1200000 in
theorem sig_order (i j : Fin 10) :
    (signature i).implies (signature j) ↔ terminal.enum j ≤ terminal.enum i := by
  change _ ↔ j = i ∨ j ∈ terminal.below i
  revert i j
  simp only [signature,Flags.implies]
  decide

theorem body_order (i j : Fin 6) :
    (signature (lastIndex i)).implies (signature (lastIndex j)) ↔ body.enum j ≤ body.enum i := by
  rw [sig_order]
  change (lastIndex j = lastIndex i ∨ lastIndex j ∈ terminal.below (lastIndex i)) ↔
    j = i ∨ j ∈ body.below i
  revert i j
  decide

/-- The common parameter u is a chosen square root of the binary
quadratic coefficient. At a double root u vanishes. -/
def row (p : ℕ) (a b u : ℂ) (i : Fin 6) : Data :=
  match i.val with
  | 0 => ⟨p,a,b,0,0,0,1⟩
  | 1 => ⟨p,a,b,0,1,1,u⟩
  | 2 => ⟨p,a,b,0,0,1,u⟩
  | 3 => ⟨p,a,b,0,1,0,0⟩
  | 4 => ⟨p,a,b,1,u,0,0⟩
  | _ => ⟨p,a,b,0,0,0,0⟩

def headRoot (p : ℕ) : ℂ := if p = 2 then 1 else 0
def ordinary (p : ℕ) := row p 1 0 (headRoot p)

def last (k : ℕ) (i : Fin 10) : Data :=
  match i.val with
  | 0 => row k 1 0 0 0
  | 1 => row k 1 0 0 1
  | 2 => row k 0 0 0 0
  | 3 => row k 1 0 0 2
  | 4 => row k 1 0 0 3
  | 5 => row k 1 0 0 4
  | 6 => row k 0 0 0 2
  | 7 => row k 1 0 0 5
  | 8 => row k 0 0 0 4
  | _ => row k 0 0 0 5

variable {k p : ℕ}

theorem lastIndex_eq (hk : 3 ≤ k) (i : Fin 6) :
    last k (lastIndex i) = ordinary k i := by
  fin_cases i <;> simp [lastIndex,last,ordinary,headRoot,show k ≠ 2 by omega]

@[simp] theorem row_p (p : ℕ) (a b u : ℂ) (i : Fin 6) : (row p a b u i).p = p := by
  fin_cases i <;> rfl

@[simp] theorem row_a (p : ℕ) (a b u : ℂ) (i : Fin 6) : (row p a b u i).a = a := by
  fin_cases i <;> rfl

@[simp] theorem ordinary_p (p : ℕ) (i : Fin 6) : (ordinary p i).p = p := row_p _ _ _ _ _

@[simp] theorem last_p (k : ℕ) (i : Fin 10) : (last k i).p = k := by
  fin_cases i <;> rfl

theorem last_valid (hk : 3 ≤ k) (i : Fin 10) : Valid k (last k i) := by
  simp [Valid];omega

theorem ordinary_valid (hp : 2 ≤ p) (hk : p ≤ k) (i : Fin 6) : Valid k (ordinary p i) := by
  simp [Valid,ordinary,hp,hk]


set_option maxHeartbeats 900000 in
theorem flags_row (hk : 3 ≤ k) (a b u : ℂ) (ha : a ≠ 0)
    (hu : u^2 = if p = 2 then a else 0) (i : Fin 6) :
    flags k (row p a b u i) = signature (lastIndex i) := by
  by_cases he : p = 2
  · subst p
    have hn : (2:ℕ) ≠ k := by omega
    rw [if_pos rfl] at hu
    fin_cases i <;> simp +decide [signature,lastIndex] <;>
      norm_num [row,flags,Data.null,Data.aligned,Data.trivial,Data.det,Data.M,Data.N,Data.quad,normQ,wedge,hu,hn]
  rw [if_neg he,sq_eq_zero_iff] at hu
  subst u
  fin_cases i <;> simp +decide [signature,lastIndex] <;>
    norm_num [row,flags,Data.null,Data.aligned,Data.trivial,Data.det,Data.M,Data.N,Data.quad,normQ,wedge,he,ha]

theorem flags_ordinary (hk : 3 ≤ k) (p : ℕ) (i : Fin 6) :
    flags k (ordinary p i) = signature (lastIndex i) :=
  flags_row hk _ _ _ one_ne_zero (by unfold headRoot;split <;> simp) i

set_option maxHeartbeats 900000 in
theorem flags_last (hk : 3 ≤ k) (i : Fin 10) :
    flags k (last k i) = signature i := by
  fin_cases i <;> simp +decide [signature] <;>
    norm_num [last,row,flags,Data.null,Data.aligned,Data.trivial,Data.det,Data.M,Data.N,Data.quad,normQ,wedge,show k ≠ 2 by omega]

end FiniteHilbert.Ten
