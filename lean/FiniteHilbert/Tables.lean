import FiniteHilbert.RowTableZ
import FiniteHilbert.Printed

/-! # Multiplication tables in the printed Hasse diagram's vertex order -/

open HilbertModality
namespace FiniteHilbert.Calculator

variable {H : HF} (r : Row H)

abbrev Tables := List (String × SparseTable)

def tables : Tables :=
  (listRow r).vertices.map fun v ↦ (render (style r) ((listRow r).name v),(r.tableZ v).sparse)

def tables? (H : HF) : Option Tables := (row? H).map tables

theorem tables_names : (tables r).map Prod.fst = (result r).names := by
  simp only [tables,Result.names_eq,result,keys,Listing.table,List.map_map]
  rfl

theorem tables?_isSome (H : HF) :
    (tables? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [tables?,Option.isSome_map,row?_isSome,finite_list]

theorem mem_tables (p : String × SparseTable) :
    p ∈ tables r ↔ ∃ a, p = (display r a,(r.tableZ (r.iso.symm a)).sparse) := by
  rw [tables,List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨r.iso v,by rw [display_iso,r.iso.symm_apply_apply]⟩
  rintro ⟨a,rfl⟩
  obtain ⟨v,rfl⟩ := r.iso.surjective a
  exact ⟨v,(listRow r).complete v,by rw [display_iso,r.iso.symm_apply_apply]⟩

theorem table_represents_iff (p : String × SparseTable) (hp : p ∈ tables r) (a : Classes H) :
    p.2.Represents a ↔ p.1 = display r a := by
  obtain ⟨b,rfl⟩ := (mem_tables r p).mp hp
  have h := ((r.tableZ_iff (r.iso.symm b) b).mpr (r.iso.apply_symm_apply _)).sparse
  simp only [(display_injective r).eq_iff]
  exact ⟨h.unique, fun he ↦ he ▸ h⟩

theorem tables?_correct {D : Result} (h : solve H = .finite D) :
    ∃ V, tables? H = some V ∧ V.map Prod.fst = D.names ∧ (V.map Prod.fst).Nodup ∧
      (∀ p ∈ V, ∀ a : Classes H, p.2.Represents a ↔ p.1 = display r a) ∧
      ∀ a : Classes H, ∃! p, p ∈ V ∧ p.2.Represents a := by
  rw [solve_eq r h]
  refine ⟨tables r, ?_, tables_names r, ?_, table_represents_iff r, fun a ↦ ?_⟩
  · rw [tables?,row?_eq r]
    rfl
  · rw [tables_names r]
    exact names_nodup r
  refine ⟨(display r a,(r.tableZ (r.iso.symm a)).sparse),⟨(mem_tables r _).mpr ⟨a,rfl⟩,
    ((r.tableZ_iff _ _).mpr (r.iso.apply_symm_apply _)).sparse⟩, ?_⟩
  rintro p ⟨hp,ha⟩
  have he := (table_represents_iff r p hp a).mp ha
  obtain ⟨b,rfl⟩ := (mem_tables r p).mp hp
  rw [display_injective r he]

end FiniteHilbert.Calculator
