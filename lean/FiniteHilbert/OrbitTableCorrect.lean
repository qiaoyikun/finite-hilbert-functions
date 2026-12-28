import FiniteHilbert.RowDimensions
import FiniteHilbert.Printed

/-!
# Correctness of the dimension and drop lists

Forgetting the numerical annotations gives the printed Hasse diagram
in the original vertex and edge orders. The proof identifies the
numbers with dimensions on the isomorphism classes themselves.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Calculator

variable {H : HF} (r : Row H)

theorem orbitTable_names : (orbitTable r).map Prod.fst = (result r).names := by
  simp only [orbitTable,Result.names_eq,result,keys,Listing.table,List.map_map]
  rfl

theorem arrowDrops_names : (arrowDrops r).map Prod.fst = (result r).arrows := by
  simp only [arrowDrops,Result.arrows_eq,result,pairs,Listing.table,List.flatMap_map,
    List.map_flatMap,List.map_map]
  rfl

theorem mem_orbitTable (p : String × Dimensions) :
    p ∈ orbitTable r ↔ ∃ a, p = (display r a,dimensionsOf a) := by
  rw [orbitTable,List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨r.iso v,by rw [display_iso,r.dimensions]⟩
  rintro ⟨a,rfl⟩
  obtain ⟨v,rfl⟩ := r.iso.surjective a
  exact ⟨v,(listRow r).complete v,by rw [display_iso,r.dimensions]⟩

theorem mem_arrowDrops (p : (String × String) × ℕ) :
    p ∈ arrowDrops r ↔ ∃ a b, Arrow a b ∧
      p = ((display r a,display r b),orbitDimension a - orbitDimension b) := by
  simp only [arrowDrops,List.mem_flatMap,List.mem_map,Listing.spec]
  constructor
  · rintro ⟨v,_,w,h,rfl⟩
    exact ⟨r.iso v,r.iso w,(r.arrow_iff v w).mpr h,by rw [display_iso,display_iso,(r.drop v w).1]⟩
  rintro ⟨a,b,h,rfl⟩
  obtain ⟨v,rfl⟩ := r.iso.surjective a
  obtain ⟨w,rfl⟩ := r.iso.surjective b
  exact ⟨v,(listRow r).complete v,w,(r.arrow_iff v w).mp h,
    by rw [display_iso,display_iso,(r.drop v w).1]⟩

theorem dimensions?_isSome (H : HF) :
    (dimensions? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [dimensions?,Option.isSome_map,row?_isSome,finite_list]

theorem dimensions?_correct {D : Result} (h : solve H = .finite D) :
    ∃ V E, dimensions? H = some (V,E) ∧ V.map Prod.fst = D.names ∧
      E.map Prod.fst = D.arrows ∧ (V.map Prod.fst).Nodup ∧ (E.map Prod.fst).Nodup ∧
      (∀ p, p ∈ V ↔ ∃ a, p = (display r a,dimensionsOf a)) ∧
      ∀ p, p ∈ E ↔ ∃ a b, Arrow a b ∧
        p = ((display r a,display r b),orbitDimension a - orbitDimension b) := by
  rw [solve_eq r h]
  refine ⟨orbitTable r,arrowDrops r,?_,orbitTable_names r,arrowDrops_names r,?_,?_,
    mem_orbitTable r,mem_arrowDrops r⟩
  · rw [dimensions?,row?_eq r]; rfl
  · rw [orbitTable_names]
    exact names_nodup r
  rw [arrowDrops_names]
  exact arrows_nodup r

end FiniteHilbert.Calculator
