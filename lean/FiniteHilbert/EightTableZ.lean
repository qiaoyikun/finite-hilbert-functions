import FiniteHilbert.IntegralTable
import FiniteHilbert.EightDiagram

/-! # Integral reduction modulo the monic cubic of F8 -/

open HilbertModality
namespace FiniteHilbert.Eight
open IntegralTable

structure DataZ where
  p : ℤ
  q : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

noncomputable def DataZ.cast (D : DataZ) : Coeff := row D.p D.q D.a D.b D.c D.d

def repZ (i : Fin 9) : DataZ :=
  match i.val with
  | 0 => DataZ.mk 0 1 0 0 0 0
  | 1 => DataZ.mk 1 0 1 0 0 0
  | 2 => DataZ.mk 1 0 0 0 1 0
  | 3 => DataZ.mk 0 0 1 0 0 0
  | 4 => DataZ.mk 1 0 0 0 0 0
  | 5 => DataZ.mk 0 0 0 1 0 0
  | 6 => DataZ.mk 0 0 0 0 1 0
  | 7 => DataZ.mk 0 0 0 0 0 1
  | _ => DataZ.mk 0 0 0 0 0 0

theorem cast_repZ (i : Fin 9) : (repZ i).cast = rep i := by
  fin_cases i <;> simp [repZ, rep, DataZ.cast]

variable {e s m : ℕ}

def lowZ (p q : ℕ) : Entry (Key e) :=
  if h : 0 < p+q ∧ p+q ≤ e ∧ q < 3 then atom (index h) else []

def wordZ (D : DataZ) (p : ℕ) : ℕ → Entry (Key e)
  | 0 => lowZ p 0
  | 1 => lowZ p 1
  | 2 => lowZ p 2
  | q+3 =>
    scale D.p (wordZ D (p+1) (q+2)) ++ scale D.q (wordZ D (p+2) (q+1)) ++
    scale D.a (wordZ D (p+4) q) ++ scale D.b (wordZ D (p+3) (q+1)) ++
    scale D.c (wordZ D (p+5) q) ++ scale D.d (wordZ D (p+4) (q+1))
termination_by q => q

theorem eval_lowZ (B : Frame e m) (p q) : eval B (lowZ p q) = M B p q := by
  unfold lowZ M
  split <;> simp

theorem eval_wordZ (B : Frame e m) (D : DataZ) (p q) :
    eval B (wordZ D p q) = W B D.cast p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    match q with
    | 0 | 1 | 2 => rw [wordZ, W, eval_lowZ]
    | q+3 =>
      rw [wordZ, high]
      simp (disch := omega) only [eval_append, eval_scale, ih]
      simp [DataZ.cast, row]

def ListAt.tableZ (P : ListAt s) (v : P.poset.Vertex) : IntegralTable :=
  number fun i j : Key (s+3) ↦ wordZ (repZ (P.idx v.idx)) (xp i+xp j) (yp i+yp j)

theorem ListAt.tableZ_correct (P : ListAt s) (v : P.poset.Vertex) :
    (P.tableZ v).Represents (P.diagram v) := by
  let B := (basis s).some
  apply number_represents _ (H := F s) ⟨_, P.mem_table B v.idx⟩ B
  intro i j
  change law B (rep _) (B i) (B j) = _
  rw [on_basis, eval_wordZ, cast_repZ]

end FiniteHilbert.Eight
