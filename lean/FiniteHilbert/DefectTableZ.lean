import FiniteHilbert.IntegralTable
import FiniteHilbert.DefectDiagram

/-! # The seven F11b classes in integral coordinates -/

open HilbertModality
namespace FiniteHilbert.Eleven
open IntegralTable

local instance : FinEnum Key := FinEnum.ofList
  [.x,.y,.z,.xy,.xz,.yy,.yz,.zz,.xyy,.xyz,.xzz,.yyy,.yyz,.yzz,.zzz] (by decide)

structure CoeffZ where
  i : ℤ
  j : ℤ
  a : ℤ
  c : ℤ
  d : ℤ

noncomputable def CoeffZ.cast (C : CoeffZ) : Coeff :=
  ⟨C.i,C.j,C.a,C.c,C.d⟩

def repZ (n : Fin 7) : CoeffZ :=
  match n.val with
  | 0 => ⟨0,0,0,0,0⟩
  | 1 => ⟨0,0,1,0,0⟩
  | 2 => ⟨0,0,0,1,0⟩
  | 3 => ⟨0,0,1,1,0⟩
  | 4 => ⟨1,0,0,0,0⟩
  | 5 => ⟨1,0,0,0,1⟩
  | _ => ⟨1,1,0,0,0⟩

theorem cast_repZ (i : Fin 7) : (repZ i).cast = rep i := by
  fin_cases i <;> simp [repZ, rep, CoeffZ.cast]

def lowZ (p q r : ℕ) : Entry Key := if p+q+r ≤ 3 then atom (tag p q r) else []

def wordZ (C : CoeffZ) (p q r : ℕ) : Entry Key :=
  if p < 2 then lowZ p q r else
  scale (-C.i) (lowZ (p-2) (q+2) r) ++ scale (-C.j) (lowZ (p-2) q (r+2)) ++
  scale C.a (lowZ (p-2) (q+3) r) ++ scale (3*C.c) (lowZ (p-2) (q+1) (r+2)) ++
  scale C.d (lowZ (p-2) q (r+3))

theorem eval_lowZ (B : Frame) (p q r) : eval B (lowZ p q r) = M B p q r := by
  unfold lowZ M
  split <;> simp

theorem eval_wordZ (B : Frame) (C : CoeffZ) (p q r) :
    eval B (wordZ C p q r) = W B C.cast p q r := by
  unfold wordZ W
  split <;> simp [CoeffZ.cast, eval_lowZ, add_assoc]

def tableZ (v : Fin 7) : IntegralTable :=
  number fun i j : Key ↦ wordZ (repZ v) (xp i+xp j) (yp i+yp j) (zp i+zp j)

theorem tableZ_correct (B : Frame) (v : Fin 7) :
    (tableZ v).Represents (diagram B v) := by
  apply number_represents _ (H := H) ⟨_,mem B (rep v)⟩ B
  intro i j
  change law B (rep v) (B i) (B j) = _
  rw [law_basis, eval_wordZ, cast_repZ]

end FiniteHilbert.Eleven
