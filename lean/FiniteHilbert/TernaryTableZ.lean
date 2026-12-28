import FiniteHilbert.SpineTableZ
import FiniteHilbert.TernaryDiagram

/-! # Integral tables for F12, with ten pairs of forms -/

open HilbertModality HilbertModality.Ternary
namespace FiniteHilbert.Twelve
open Spine IntegralTable

local instance : FinEnum Side := FinEnum.ofList [.y,.z,.xy,.xz,.yy,.yz,.zz] (by decide)

structure PairZ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def PairZ.entry (C : PairZ) : ℕ → ℕ → ℤ
  | 3,0 => C.a
  | 2,1 => C.b
  | 1,2 => C.c
  | 0,3 => C.d
  | 2,0 => C.u
  | 1,1 => C.v
  | 0,2 => C.w
  | _,_ => 0

noncomputable def PairZ.cast (C : PairZ) : Pair :=
  ⟨C.a,C.b,C.c,C.d,C.u,C.v,C.w⟩

theorem cast_entry (C : PairZ) (q r) : (C.entry q r : ℂ) = C.cast.entry q r := by
  unfold PairZ.entry Pair.entry
  split <;> simp [PairZ.cast]

def sdZ (a u : ℤ) : PairZ := ⟨a,0,1,0,u,0,0⟩
def cubeZ (a u v w : ℤ) : PairZ := ⟨a,0,0,0,u,v,w⟩

def repZ : Fin 10 → PairZ :=
  ![sdZ 1 1,sdZ 1 0,sdZ 0 1,sdZ 0 0,cubeZ 1 0 0 1,cubeZ 1 0 1 0,cubeZ 1 0 0 0,
    cubeZ 0 0 1 0,cubeZ 0 1 0 0,cubeZ 0 0 0 0]

theorem cast_repZ (i : Fin 10) : (repZ i).cast = rep i := by
  fin_cases i <;> simp [repZ, rep, sdZ, sd, cubeZ, cube, PairZ.cast]

variable {e m : ℕ}

def wordZ (C : PairZ) (p q r : ℕ) : Entry (Key e) :=
  if 0 < q+r then
    if p+q+r < 3 then atom (.inr (tag p q r))
    else if p+q+r = 3 then scale (C.entry q r) (pureZ e) else []
  else pureZ p

theorem eval_wordZ (B : BasisAt e m) (C : PairZ) (p q r) :
    IntegralTable.eval B (wordZ C p q r) = W B C.cast p q r := by
  unfold wordZ W
  split_ifs <;> simp [cast_entry]

def tableZ (s : ℕ) (v : Fixed.f12.Vertex) : IntegralTable :=
  number fun i j : Key (s+4) ↦ wordZ (repZ v.idx) (xp i+xp j) (yp i+yp j) (zp i+zp j)

theorem tableZ_correct (s : ℕ) (v : Fixed.f12.Vertex) :
    (tableZ s v).Represents (diagram s v) := by
  let B := (basis s).some
  apply number_represents _ (H := HilbertModality.Ternary.F s) ⟨_,mem B (rep v.idx)⟩ B
  intro i j
  change law B (rep v.idx) (B i) (B j) = _
  rw [law_basis, eval_wordZ, cast_repZ]

end FiniteHilbert.Twelve
