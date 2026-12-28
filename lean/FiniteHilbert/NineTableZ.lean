import FiniteHilbert.SpineTableZ
import FiniteHilbert.NineDiagram

/-! # F9 with a nonempty terminal string, including its exceptional cubic -/

open HilbertModality
namespace FiniteHilbert.Nine
open Spine IntegralTable

local instance : FinEnum Side := FinEnum.ofList [.y,.z,.w] (by decide)

structure DataZ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  l : ℤ
  f : ℤ
  g : ℤ
  j : ℤ
  p : ℤ

noncomputable def DataZ.cast (D : DataZ) : Data :=
  ⟨D.a,D.b,D.c,D.d,D.l,D.f,D.g,D.j,D.p⟩

def doubleZ (e : ℕ) (j : ℤ) : DataZ :=
  if e = 3 then ⟨-1,0,-2,0,0,0,0,j,1⟩ else ⟨1,0,0,0,0,0,0,j,1⟩

/-- R₂ S₁ R₁ A₂ D₁ S₀ R₀ A₁ B₂ D₀ A₀ Cg B₁ Ch B₀ Ct Ca C₀. -/
def repZ (e : ℕ) (i : Fin 18) : DataZ :=
  match i.val with
  | 0 => ⟨0,0,0,1,0,1,0,1,0⟩
  | 1 => ⟨0,0,1,0,0,0,0,1,1⟩
  | 2 => ⟨0,0,0,1,0,1,0,0,0⟩
  | 3 => ⟨0,1,1,0,0,0,0,1,0⟩
  | 4 => doubleZ e 1
  | 5 => ⟨0,0,1,0,0,0,0,0,1⟩
  | 6 => ⟨0,0,0,1,0,0,0,0,0⟩
  | 7 => ⟨0,1,1,0,0,0,1,0,0⟩
  | 8 => ⟨0,0,1,0,0,0,0,1,0⟩
  | 9 => doubleZ e 0
  | 10 => ⟨0,1,1,0,0,0,0,0,0⟩
  | 11 => ⟨1,0,0,0,0,1,0,1,0⟩
  | 12 => ⟨0,0,1,0,0,0,1,0,0⟩
  | 13 => ⟨1,0,0,0,0,0,0,1,0⟩
  | 14 => ⟨0,0,1,0,0,0,0,0,0⟩
  | 15 => ⟨1,0,0,0,0,0,1,0,0⟩
  | 16 => ⟨1,0,0,0,0,1,0,0,0⟩
  | _ => ⟨1,0,0,0,0,0,0,0,0⟩

theorem cast_repZ (e : ℕ) (i : Fin 18) : (repZ e i).cast = rep e i := by
  fin_cases i <;> simp [repZ, rep, DataZ.cast, double, doubleZ] <;>
    split <;> norm_num

variable {e m : ℕ}

def mixedZ (D : DataZ) (i : ℕ) (s : Side) : Entry (Key e) :=
  if i = 1 then term (match s with
    | .y => D.a
    | .z => D.b
    | .w => 0) (.inr .w)
  else []

def prodZ (D : DataZ) : Side → Side → Entry (Key e)
  | .y,.y => term D.c (.inr .w) ++ scale (D.a*D.p) (pureZ (e-1)) ++ scale D.f (pureZ e)
  | .y,.z | .z,.y => term D.d (.inr .w) ++ scale D.g (pureZ e)
  | .z,.z => term D.l (.inr .w) ++ scale D.j (pureZ e)
  | .y,.w | .w,.y => scale D.p (pureZ e)
  | _,_ => []

def entryZ (D : DataZ) : Key e → Key e → Entry (Key e)
  | .inl i,.inl j => pureZ (i.val+1+(j.val+1))
  | .inl i,.inr s | .inr s,.inl i => mixedZ D (i.val+1) s
  | .inr s,.inr t => prodZ D s t

theorem eval_mixedZ (B : BasisAt e m) (D : DataZ) (i s) :
    eval B (mixedZ D i s) = mixed B D.cast i s := by
  cases s <;> by_cases h : i = 1 <;> simp [mixedZ, mixed, h, first, DataZ.cast, W]

theorem eval_prodZ (B : BasisAt e m) (D : DataZ) (s t) :
    eval B (prodZ D s t) = prod B D.cast s t := by
  cases s <;> cases t <;> simp [prodZ, prod, DataZ.cast, W, X, add_assoc]

theorem eval_entryZ (B : BasisAt e m) (D : DataZ) (a b) :
    eval B (entryZ D a b) = entry B D.cast a b := by
  cases a <;> cases b <;> simp [entryZ, entry, eval_mixedZ, eval_prodZ]

def tableZ (s : ℕ) (v : Fixed.f9tail.Vertex) : IntegralTable :=
  number (entryZ (e := s+3) (repZ (s+3) v.idx))

theorem tableZ_correct (s : ℕ) (v : Fixed.f9tail.Vertex) :
    (tableZ s v).Represents (diagram s v) := by
  let B := (basis s).some
  apply number_represents _ (H := F s) ⟨_, mem B (valid_rep _ v.idx)⟩ B
  intro i j
  change law B (rep _ _) (B i) (B j) = _
  rw [law_basis, eval_entryZ, cast_repZ]

end FiniteHilbert.Nine
