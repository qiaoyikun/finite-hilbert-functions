import FiniteHilbert.PencilDouble
import FiniteHilbert.Fixed

/-! Each cover can be made by adding one monomial to one of the two conics. -/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace FiniteHilbert.Pencils

def path (Q : Pair) (first : Bool) (i j : Fin 3) (t : ℂ) (v : V) : W :=
  let w := t*(coords.symm v i*coords.symm v j)
  if first then ((Q v).1+w,(Q v).2) else ((Q v).1,(Q v).2+w)

theorem xyz (x y z : ℂ) :
    (coords.symm (x,y,z) 0,coords.symm (x,y,z) 1,coords.symm (x,y,z) 2) = (x,y,z) :=
  coords.apply_symm_apply _

theorem path_formula (Q : Pair) (first : Bool) (i j : Fin 3) (t x y z : ℂ) :
    path Q first i j t (x,y,z) =
      let w := t*(![x,y,z] i*![x,y,z] j)
      if first then ((Q (x,y,z)).1+w,(Q (x,y,z)).2)
      else ((Q (x,y,z)).1,(Q (x,y,z)).2+w) := by
  have he : coords.symm (x,y,z) = ![x,y,z] := by
    have h := xyz x y z
    simp only [Prod.mk.injEq] at h
    funext a
    fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simp only [path,he]

theorem four_five {t : ℂ} (ht : t ≠ 0) :
    EquivPair (path (shape 4) true 0 1 t) (shape 3) := by
  have h : EquivPair (path (shape 4) true 0 1 t) (splitPair (t⁻¹^2) (t⁻¹^2) 0
      (-2*t⁻¹^2) 1 0) := by
    apply EquivPair.of_move (shear (inv_ne_zero ht) one_ne_zero (-t⁻¹) 0) gl_id
    intro x y z
    rw [path_formula]
    simp [shape,splitPair,Prod.ext_iff,mul_add,ht]
    constructor <;> field_simp <;> ring
  apply h.trans
  have hh := single_cross (t⁻¹^2) (t⁻¹^2) (-2*t⁻¹^2) one_ne_zero
  have hn : t⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  rw [if_neg hn] at hh
  exact hh

theorem step (i j : Fin 8) (h : j ∈ Fixed.pencils.children i) :
    ∃ (first : Bool) (p q : Fin 3), ∀ t : ℂ, t ≠ 0 →
      EquivPair (path (shape j) first p q t) (shape i) := by
  have hc : ∀ p q, q ∈ Fixed.pencils.children p →
      p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨
      p = 2 ∧ q = 4 ∨ p = 3 ∧ q = 4 ∨ p = 3 ∧ q = 5 ∨
      p = 4 ∧ q = 6 ∨ p = 5 ∧ q = 7 ∨ p = 6 ∧ q = 7 := by decide
  rcases hc i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨false,1,1,fun t ht ↦ ?_⟩
    have hh := diagonal 1 t 1 0 one_ne_zero
    rw [if_neg one_ne_zero,if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,0,0,fun t ht ↦ ?_⟩
    have hh := diagonal t 0 1 0 one_ne_zero
    rw [if_neg ht,if_pos rfl] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,1,2,fun t ht ↦ ?_⟩
    convert cross 0 1 0 one_ne_zero ht using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,2,2,fun t ht ↦ ?_⟩
    convert double_regular 0 0 1 one_ne_zero ht using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring
  · exact ⟨true,0,1,fun _ ht ↦ four_five ht⟩
  · refine ⟨false,1,1,fun t ht ↦ ?_⟩
    have hh := single_cross 0 t 0 one_ne_zero
    rw [if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,splitPair];ring
  · refine ⟨false,0,2,fun t ht ↦ ?_⟩
    have hh := double_rank_one 0 0 t one_ne_zero
    rw [if_neg ht] at hh
    convert hh using 1
    funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring
  · refine ⟨true,0,2,fun t ht ↦ ?_⟩
    have hh := single_cross 1 0 0 ht
    rw [if_pos rfl] at hh
    apply EquivPair.trans _ hh
    apply EquivPair.of_move gl_id exchange
    intro x y z
    simp only [id,path_formula]
    simp [shape,splitPair];ring
  refine ⟨false,1,1,fun t ht ↦ ?_⟩
  have hh := double_rank_one 0 1 0 ht
  rw [if_pos rfl] at hh
  convert hh using 1
  funext ⟨x,y,z⟩;rw [path_formula];simp [shape,dbl];ring

end FiniteHilbert.Pencils
