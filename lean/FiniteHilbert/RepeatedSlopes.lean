import FiniteHilbert.DiagonalChartCount
import FiniteHilbert.IsolateLabel

/-! The three coincident choices in the normalized affine chart give the same discrete class. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open SymSq

theorem repeated {x y z : ℂ} (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) :
    Represents [(x,1),(x,1),(y,1),(z,1)] (discrete 3) := by
  let L : Blocks ℂ := [(x,1),(x,1),(y,1),(z,1)]
  have ha : Admissible L := by
    refine Collision.admissible_of_two (by simp [L]) ?_
    exact Finset.one_lt_card.mpr ⟨x,by simp [L,rootsOf],y,by simp [L,rootsOf],h⟩
  obtain ⟨w,hw⟩ := (admissible_iff (show size L = 4 by rfl)).mp ha
  have he : w = discrete 3 := by
    apply (hw.eq_iff (table_represents _)).mpr
    obtain ⟨a,b,c,d,hd,hx,hy,hz,ux,uy,uz⟩ := to_three h i j
    exact ⟨a,b,c,d,hd,by simp [L,Avoids,hx,hy,hz],by simp [L,moved,table,ux,uy,uz]⟩
  exact he ▸ hw

theorem bad_class (h : ¬ Good x) : family x ∈ orbit (discrete 3) := by
  apply (Diagonal.law_iff _ _).mpr
  simp only [Good,not_and_or,not_not] at h
  rcases h with rfl | rfl | rfl
  · refine Deformation.perm_rep (repeated (x := 0) (y := 1) (z := 2)
      (by norm_num) (by norm_num) (by norm_num)) ?_
    exact (List.perm_middle (l₁ := [(0,1),(1,1),(2,1)]) (l₂ := [])).symm
  · refine Deformation.perm_rep (repeated (x := 1) (y := 0) (z := 2)
      (by norm_num) (by norm_num) (by norm_num)) ?_
    exact (List.Perm.cons _ (.swap ..)).trans
      (List.perm_middle (l₁ := [(0,1),(1,1),(2,1)]) (l₂ := [])).symm
  refine Deformation.perm_rep (repeated (x := 2) (y := 0) (z := 1)
    (by norm_num) (by norm_num) (by norm_num)) ?_
  exact List.perm_append_comm (l₁ := [(2,1),(2,1)]) (l₂ := [(0,1),(1,1)])

theorem bad_iff : family x ∈ orbit (discrete 3) ↔ ¬ Good x := by
  refine ⟨fun h hx ↦ ?_,bad_class⟩
  obtain ⟨t,he,_⟩ := chart_value hx
  have hh := (simple_represents (good_iff.mp hx)).unique ((Diagonal.law_iff _ _).mp h)
  exact generic_ne t 3 (he.symm.trans hh)

end FiniteHilbert.Segre.Four.Chart
