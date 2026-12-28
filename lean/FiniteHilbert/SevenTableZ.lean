import FiniteHilbert.SpineTableZ
import FiniteHilbert.SevenDiagram

/-! # Integral tables for the thirteen and fourteen vertex diagrams in F7 -/

open HilbertModality
namespace FiniteHilbert.Seven
open Spine IntegralTable

local instance : FinEnum Side := FinEnum.ofList [.y,.xy,.yy,.r] (by decide)

structure DataZ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def DataZ.Q (D : DataZ) : ℕ → ℤ
  | 1 => D.a
  | 2 => D.b
  | 3 => D.c
  | _ => 0

def DataZ.U (D : DataZ) : ℕ → ℤ
  | 1 => D.u
  | 2 => D.v
  | 3 => D.w
  | _ => 0

noncomputable def DataZ.cast (D : DataZ) : Data :=
  ⟨D.a,D.b,D.c,D.d,D.u,D.v,D.w⟩

@[simp] theorem cast_Q (D : DataZ) (q) : D.cast.Q q = (D.Q q : ℂ) := by
  match q with
  | 0 | 1 | 2 | 3 | _+4 => simp [Data.Q, DataZ.Q, DataZ.cast]

@[simp] theorem cast_U (D : DataZ) (q) : D.cast.U q = (D.U q : ℂ) := by
  match q with
  | 0 | 1 | 2 | 3 | _+4 => simp [Data.U, DataZ.U, DataZ.cast]

def rowRZ (b c : ℤ) : DataZ := ⟨0,1,0,b,0,0,c⟩
def rowDZ (d b c : ℤ) : DataZ := ⟨1,0,0,b,0,c,d⟩
def rowOZ (a q c : ℤ) : DataZ := ⟨a,0,1,q,0,c,0⟩

def repZ (i : Fin 14) : DataZ :=
  match i.val with
  | 0 => rowOZ 1 1 0
  | 1 => rowOZ 0 1 0
  | 2 => rowRZ 1 0
  | 3 => rowOZ 1 0 1
  | 4 => rowOZ 0 0 1
  | 5 => rowRZ 0 1
  | 6 => rowOZ 1 0 0
  | 7 => rowDZ 1 1 0
  | 8 => rowOZ 0 0 0
  | 9 => rowRZ 0 0
  | 10 => rowDZ 1 0 0
  | 11 => rowDZ 0 1 0
  | 12 => rowDZ 0 0 1
  | _ => rowDZ 0 0 0

theorem cast_repZ (i : Fin 14) : (repZ i).cast = rep i := by
  fin_cases i <;> simp [repZ, rep, rowRZ, rowDZ, rowOZ, DataZ.cast, rowR, rowD, rowO]

variable {e m s : ℕ}

def wordZ (D : DataZ) (p q : ℕ) : Entry (Key e) :=
  if 0 < q then
    if p+q < 3 then atom (.inr (tag p q))
    else if p+q = 3 then
      (term (D.Q q) (.inr .r) ++ scale (D.Q (q-1)*D.d) (pureZ (e-1))) ++
      scale (D.U q) (pureZ e)
    else if p+q = 4 then scale (D.Q (q-1)*D.d) (pureZ e) else []
  else pureZ p

def timesRZ (D : DataZ) (p q : ℕ) : Entry (Key e) :=
  if p = 0 ∧ q = 1 then scale D.d (pureZ e) else []

def productZ (D : DataZ) (a b : Key e) : Entry (Key e) :=
  if a = .inr .r then timesRZ D (xp b) (yp b) else
  if b = .inr .r then timesRZ D (xp a) (yp a) else
  wordZ D (xp a+xp b) (yp a+yp b)

theorem eval_wordZ (B : BasisAt e m) (D : DataZ) (p q) :
    eval B (wordZ D p q) = W B D.cast p q := by
  have hd : D.cast.d = (D.d : ℂ) := rfl
  unfold W wordZ
  split_ifs <;> simp [hd, X, R, add_assoc]

theorem eval_timesRZ (B : BasisAt e m) (D : DataZ) (p q) :
    eval B (timesRZ D p q) = timesR B D.cast p q := by
  unfold timesR timesRZ
  split <;> simp [DataZ.cast, X]

theorem productZ_correct (B : BasisAt e m) (D : DataZ) (a b : Key e) :
    law B D.cast (B a) (B b) = eval B (productZ D a b) := by
  rw [law, Words.table_apply, productZ]
  split_ifs <;> simp [eval_wordZ, eval_timesRZ]

def tableZ (s : ℕ) (i : Fin 14) := number (productZ (e := s+5) (repZ i))

theorem tableZ_correct (B : FrameAt s) (hs : s+5 ≠ 6) (i : Fin 14) :
    (tableZ s i).Represents (ofLaw (H := F s) ⟨table B i,mem B hs (valid_rep _)⟩) := by
  apply number_represents _ _ B
  intro a b
  change table B i (B a) (B b) = _
  rw [table, ← cast_repZ, productZ_correct]

theorem short_tableZ (i : Fixed.f7short.Vertex) :
    (tableZ 0 (short i.idx)).Represents (shortDiagram i) :=
  tableZ_correct (basis 0).some (by decide) _

theorem long_tableZ (he : 7 ≤ s+5) (i : Fixed.f7long.Vertex) :
    (tableZ s i.idx).Represents (longDiagram s he i) :=
  tableZ_correct (basis s).some (by omega) _

end FiniteHilbert.Seven
