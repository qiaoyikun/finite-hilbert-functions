import FiniteHilbert.IntegralTable
import FiniteHilbert.TenDiagram

/-! # F10 in integral coordinates, including all layers and the terminal diagram -/

open HilbertModality
namespace FiniteHilbert.Ten
open Fixed FiniteHilbert.Ternary IntegralTable

structure DataZ where
  p : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  l : ℤ
  m : ℤ

noncomputable def DataZ.cast (D : DataZ) : Data :=
  ⟨D.p,D.a,D.b,D.c,D.d,D.l,D.m⟩

def rowZ (p : ℕ) (a b u : ℤ) (i : Fin 6) : DataZ :=
  match i.val with
  | 0 => ⟨p,a,b,0,0,0,1⟩
  | 1 => ⟨p,a,b,0,1,1,u⟩
  | 2 => ⟨p,a,b,0,0,1,u⟩
  | 3 => ⟨p,a,b,0,1,0,0⟩
  | 4 => ⟨p,a,b,1,u,0,0⟩
  | _ => ⟨p,a,b,0,0,0,0⟩

def headRootZ (p : ℕ) : ℤ := if p = 2 then 1 else 0
def ordinaryZ (p : ℕ) := rowZ p 1 0 (headRootZ p)

def lastZ (k : ℕ) (i : Fin 10) : DataZ :=
  match i.val with
  | 0 => rowZ k 1 0 0 0
  | 1 => rowZ k 1 0 0 1
  | 2 => rowZ k 0 0 0 0
  | 3 => rowZ k 1 0 0 2
  | 4 => rowZ k 1 0 0 3
  | 5 => rowZ k 1 0 0 4
  | 6 => rowZ k 0 0 0 2
  | 7 => rowZ k 1 0 0 5
  | 8 => rowZ k 0 0 0 4
  | _ => rowZ k 0 0 0 5

def labelZ (p : ℕ) : (n : ℕ) → (layers n).V → DataZ
  | 0 => fun (x : Glue lastStep) ↦ match x with
    | .upper i => ordinaryZ p i.idx
    | .lower j => lastZ (p+1) j.idx
  | n+1 => fun (x : Glue (join n)) ↦ match x with
    | .upper i => ordinaryZ p i.idx
    | .lower y => labelZ (p+1) n y

theorem cast_ordinaryZ (p : ℕ) (i : Fin 6) : (ordinaryZ p i).cast = ordinary p i := by
  fin_cases i <;> simp [ordinaryZ, ordinary, rowZ, row, DataZ.cast, headRootZ, headRoot]

theorem cast_lastZ (k : ℕ) (i : Fin 10) : (lastZ k i).cast = last k i := by
  fin_cases i <;> simp [lastZ, last, rowZ, row, DataZ.cast]

theorem cast_labelZ (p n : ℕ) (x : (layers n).V) :
    (labelZ p n x).cast = label p n x := by
  induction n generalizing p with
  | zero =>
    change Glue lastStep at x
    cases x with
    | upper i => exact cast_ordinaryZ _ _
    | lower j => exact cast_lastZ _ _
  | succ n ih =>
    change Glue (join n) at x
    cases x with
    | upper i => exact cast_ordinaryZ _ _
    | lower j => exact ih _ _

variable {n k m : ℕ}

def pureZ (i : ℕ) : Entry (Key k) :=
  if h : 0 < i ∧ i ≤ k then atom (.inl (.inl ⟨i-1,by omega⟩)) else []

def mixedZ (i : ℕ) : Entry (Key k) :=
  if h : 0 < i ∧ i ≤ k then atom (.inl (.inr ⟨i-1,by omega⟩)) else []

def entryZ (D : DataZ) : Key k → Key k → Entry (Key k)
  | .inl (.inl i), .inl (.inl j) => pureZ (i.val+1+(j.val+1))
  | .inl (.inl i), .inl (.inr j) | .inl (.inr i), .inl (.inl j) =>
      mixedZ (i.val+1+(j.val+1))
  | .inl (.inr i), .inl (.inr j) =>
      scale D.a (pureZ (i.val+j.val+D.p)) ++ scale D.b (pureZ (i.val+j.val+D.p+1))
  | .inl (.inr i), .inr _ | .inr _, .inl (.inr i) =>
      if i.val = 0 then scale D.d (pureZ k) ++ scale D.c (mixedZ k) else []
  | .inr _, .inr _ => scale D.m (pureZ k) ++ scale D.l (mixedZ k)
  | _, _ => []

theorem eval_pureZ (B : Frame k m) (p) : eval B (pureZ p) = P B p := by
  unfold pureZ P
  split <;> simp

theorem eval_mixedZ (B : Frame k m) (p) : eval B (mixedZ p) = Y B p := by
  unfold mixedZ Y
  split <;> simp

theorem eval_entryZ (B : Frame k m) (D : DataZ) (a b) :
    eval B (entryZ D a b) = entry B D.cast a b := by
  rcases a with (i|i)|i <;> rcases b with (j|j)|j <;>
    simp [entryZ, entry, T, V, square, Data.M, Data.N, DataZ.cast, eval_pureZ, eval_mixedZ] <;>
    split <;> simp [eval_pureZ, eval_mixedZ]

def tableZ (n : ℕ) (x : (layers n).V) : IntegralTable :=
  number (entryZ (k := n+3) (labelZ 2 n x))

theorem tableZ_correct (n : ℕ) (hn : (n+2)%3 ≠ 1) (x : (layers n).V) :
    (tableZ n x).Represents (diagram n hn x) := by
  let B := (basis n).some
  apply number_represents _ (table B x) B
  intro i j
  change law B (label 2 n x) (B i) (B j) = _
  rw [on_basis, eval_entryZ, cast_labelZ]

end FiniteHilbert.Ten
