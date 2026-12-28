import FiniteHilbert.IntegralTable
import FiniteHilbert.ShortBinary
import FiniteHilbert.MiddleBinary
import FiniteHilbert.LongBinary

/-! # Integral radical bases for the three F4 diagrams -/

open HilbertModality
namespace FiniteHilbert
open IntegralTable

namespace TwoStrings

/-- The binary normal forms use an endpoint in {0,1} and a pure
summand of the square, optionally accompanied by a mixed word. -/
structure DataZ where
  tip : ℤ
  pure : ℕ
  mixed : Option ℕ

noncomputable def DataZ.rule (z : DataZ) : Rule :=
  ⟨z.tip, (match z.mixed with
    | none => []
    | some r => [.mixed r 1]) ++ [.pure z.pure 1]⟩

variable {e b d : ℕ}

def pureZ (i : ℕ) : Entry (Idx e b) :=
  if hi : i < e then atom (.inl ⟨i,hi⟩) else []

def mixedZ (z : DataZ) (i : ℕ) : Entry (Idx e b) :=
  if hi : i < b then atom (.inr ⟨i,hi⟩) else scale z.tip (pureZ i)

def productZ (z : DataZ) : Idx e b → Idx e b → Entry (Idx e b)
  | .inl i, .inl j => pureZ (i.val+j.val+1)
  | .inl i, .inr j => mixedZ z (i.val+j.val+1)
  | .inr i, .inl j => mixedZ z (i.val+j.val+1)
  | .inr i, .inr j =>
    (match z.mixed with
      | none => []
      | some r => mixedZ z (i.val+j.val+r)) ++ pureZ (i.val+j.val+z.pure)

def tableZ (e b : ℕ) (z : DataZ) : IntegralTable :=
  number (productZ (e := e) (b := b) z)

theorem eval_pureZ (B : Frame e b d) (i) : eval B (pureZ i) = P B i := by
  unfold pureZ P
  split <;> simp

theorem eval_mixedZ (B : Frame e b d) (z : DataZ) (i) :
    eval B (mixedZ z i) = Y B z.rule i := by
  unfold mixedZ Y
  split <;> simp [eval_pureZ, DataZ.rule]

theorem tableZ_correct {H : HF} (B : Frame e b (radicalDim H)) (z : DataZ)
    (L : Rule) (he : z.rule = L) (h : law B L ∈ X H) :
    (tableZ e b z).Represents (ofLaw (H := H) ⟨law B L,h⟩) := by
  subst L
  apply number_represents _ _ B
  intro i j
  change law B z.rule (B i) (B j) = _
  rw [on_basis]
  cases i <;> cases j <;> simp only [productZ, products, eval_pureZ, eval_mixedZ]
  rcases z with ⟨t,k,_|r⟩ <;>
    simp [square, DataZ.rule, value, eval_pureZ, eval_mixedZ]

end TwoStrings

namespace Binary
open TwoStrings

def Short.tableZ {a : ℕ} (i : Fin a) : IntegralTable :=
  TwoStrings.tableZ a a ⟨0,index i-1,none⟩

theorem Short.tableZ_correct {a : ℕ} (ha : 2 ≤ a) (i : Fin a) :
    (tableZ i).Represents (diagram ha i) := by
  let B := (frame a a (a := a) (s := 0) rfl).some
  exact TwoStrings.tableZ_correct B _ _ (by simp [DataZ.rule, single])
    (member B (bounds i).1)

def Middle.tableZ {t : ℕ} (v : Vertex t) : IntegralTable :=
  if upper t v then TwoStrings.tableZ (t+1) (t+1+1) ⟨0,index t v-1,none⟩
  else TwoStrings.tableZ (t+1+1) (t+1) ⟨if index t v = 2 then 1 else 0,index t v-1,none⟩

theorem Middle.tableZ_correct {t : ℕ} (ht : 1 ≤ t) (v : Vertex t) :
    (tableZ v).Represents (diagram ht v) := by
  let B : Upper (t+1) := (frame (t+1) (t+1+1) (a := t+1) (s := 1) (by omega)).some
  let C : Lower (t+1) := (frame (t+1+1) (t+1) (a := t+1) (s := 1) rfl).some
  change (tableZ v).Represents (ofLaw (H := H (t+1)) ⟨productAt B C v,member B C v⟩)
  simp only [tableZ, productAt]
  split
  · apply TwoStrings.tableZ_correct
    simp [DataZ.rule, single]
  · apply TwoStrings.tableZ_correct
    simp [DataZ.rule, lower, tip, apply_ite]

def Long.tableZ {t : ℕ} (s : ℕ) (v : (triangle t).V) : IntegralTable :=
  let p := coords 1 t v
  TwoStrings.tableZ (t+1+s) (t+1) ⟨0,s+p.2-1,some p.1⟩

theorem Long.tableZ_correct {t s : ℕ} (ht : 1 ≤ t) (hs : 2*t ≤ s) (v : (triangle t).V) :
    (tableZ s v).Represents (diagram ht hs v) := by
  let B : BasisAt (t+1) s := (frame _ _ rfl).some
  exact TwoStrings.tableZ_correct B _ _ (by simp [DataZ.rule, rule])
    (member B ⟨by omega,by omega⟩ (label v))

end Binary

end FiniteHilbert
