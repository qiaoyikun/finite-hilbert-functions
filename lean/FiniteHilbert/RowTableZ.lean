import FiniteHilbert.StretchTableZ
import FiniteHilbert.BinaryTableZ
import FiniteHilbert.ScalarTableZ
import FiniteHilbert.SevenTableZ
import FiniteHilbert.EightTableZ
import FiniteHilbert.NineTableZ
import FiniteHilbert.TenTableZ
import FiniteHilbert.DefectTableZ
import FiniteHilbert.TernaryTableZ
import FiniteHilbert.OneQuadricTableZ
import FiniteHilbert.PencilOutputTableZ
import FiniteHilbert.PencilRelationTableZ
import FiniteHilbert.ClosedTables
import FiniteHilbert.Classification

/-! # Integral multiplication tables for the entire finite list -/

open HilbertModality
namespace FiniteHilbert.Row

variable {H : HF}

/-- The basis for the full truncation uses lexicographic order on monomials.
The other bases are ordered as in the families of normal forms. -/
def tableZ (r : Row H) : r.diagram.V → IntegralTable :=
  match r with
  | .field => fun _ ↦ Calculator.singletonTable [1]
  | .f1 n e .. => fun _ ↦ Calculator.singletonTable (fullSequence n e)
  | .f2 n s .. => Stretch.tableZ (n := n) s
  | .f3 n .. => OneQuadric.tableZ (n := n)
  | .f4zero t _ => Binary.Short.tableZ (a := t+1)
  | .f4one t _ => Binary.Middle.tableZ (t := t)
  | .f4long t s .. => Binary.Long.tableZ (t := t) s
  | .f5 s _ => ScalarTail.Three.tableZ (s-1)
  | .f6 s _ => ScalarTail.Four.tableZ (s-2)
  | .f7short => fun v : Fixed.f7short.Vertex ↦ Seven.tableZ 0 (Seven.short v.idx)
  | .f7long s _ => fun v : Fixed.f7long.Vertex ↦ Seven.tableZ (s-2) v.idx
  | .f8a => Eight.three.tableZ
  | .f8b => Eight.four.tableZ
  | .f8c => Eight.five.tableZ
  | .f9zero => Pencils.outputTableZ
  | .f9tail s _ => Nine.tableZ (s-1)
  | .f10 m _ => Ten.tableZ m
  | .f11a => Pencils.relationTableZ
  | .f11b => Eleven.tableZ
  | .f12 s _ => Twelve.tableZ (s-2)

private theorem transport_table {P : Type} [PartialOrder P] {K : HF}
    (h : H = K) (e : P ≃o Classes H) (v : P) {T : IntegralTable}
    (ht : T.Represents (e v)) :
    T.Represents ((Eq.mp (congrArg (fun L ↦ P ≃o Classes L) h) e) v) := by
  subst K
  exact ht

theorem tableZ_correct (r : Row H) (v : r.diagram.V) :
    (r.tableZ v).Represents (r.iso v) := by
  cases r with
  | field => exact Calculator.singletonTable_correct field_card _
  | f1 n e hn he => exact Calculator.singletonTable_correct (full_card hn he) _
  | f2 n s hn hs => exact Stretch.tableZ_correct (by omega : 1 ≤ n) hs v
  | f3 n hn => exact OneQuadric.tableZ_correct (by omega : 2 ≤ n) v
  | f4zero t ht =>
    have he : Binary.Short.H (t+1) = [1,2] ++ block 2 t := by
      simp [Binary.Short.H,TwoStrings.hilbert,block,List.replicate_succ]
    exact transport_table he (Binary.Short.diagram (a := t+1) (by omega)) v
      (Binary.Short.tableZ_correct (by omega : 2 ≤ t+1) v)
  | f4one t ht =>
    have he : Binary.Middle.H (t+1) = [1,2] ++ block 2 t ++ [1] := by
      simp [Binary.Middle.H,TwoStrings.hilbert,block,List.replicate_succ]
    exact transport_table he (Binary.Middle.diagram ht) v (Binary.Middle.tableZ_correct ht v)
  | f4long t s ht hs =>
    have he : TwoStrings.hilbert (t+1) s = [1,2] ++ block 2 t ++ block 1 s := by
      simp [TwoStrings.hilbert,block,List.replicate_succ]
    exact transport_table he (Binary.Long.diagram ht hs) v (Binary.Long.tableZ_correct ht hs v)
  | f5 s hs =>
    match s with
    | 0 => omega
    | t+1 => exact ScalarTail.Three.tableZ_correct t v
  | f6 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact ScalarTail.Four.tableZ_correct t v
  | f7short => exact Seven.short_tableZ v
  | f7long s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Seven.long_tableZ (s := t) (by omega) v
  | f8a => exact Eight.three.tableZ_correct v
  | f8b => exact Eight.four.tableZ_correct v
  | f8c => exact Eight.five.tableZ_correct v
  | f9zero => exact Pencils.outputTableZ_correct v
  | f9tail s hs =>
    match s with
    | 0 => omega
    | t+1 => exact Nine.tableZ_correct t v
  | f10 m hm => exact Ten.tableZ_correct m hm v
  | f11a => exact Pencils.relationTableZ_correct v
  | f11b => exact Eleven.tableZ_correct Eleven.basis.some v
  | f12 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Twelve.tableZ_correct t v

theorem tableZ_iff (r : Row H) (v : r.diagram.V) (a : Classes H) :
    (r.tableZ v).Represents a ↔ r.iso v = a :=
  ⟨(r.tableZ_correct v).unique, fun h ↦ h ▸ r.tableZ_correct v⟩

theorem tableZ_injective (r : Row H) : Function.Injective r.tableZ := by
  intro v w h
  apply r.iso.injective
  rw [← tableZ_iff, h]
  exact r.tableZ_correct w

theorem integral (r : Row H) (a : Classes H) : ∃ T : IntegralTable, T.Represents a :=
  ⟨r.tableZ (r.iso.symm a), (r.tableZ_iff _ a).mpr (r.iso.apply_symm_apply _)⟩

end FiniteHilbert.Row
