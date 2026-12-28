import FiniteHilbert.GeneratorProduct
import FiniteHilbert.RelationReduction
import FiniteHilbert.DefectNormal

/-!
# The single relation for H = (1,3,5,7)

Differentiating the lifted quadratic gives all the conditions, including
those on its three cubic multiples. The range lies in the radical square.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Eleven
open Variation

variable (B : Frame) (C : Coeff) {p q r : ℕ}

def words : Variation.Chart (law B C) (three (W B C)) B where
  toTable := by
    apply Table.of_generators (comm B C) (assoc B C)
    intro m hm i
    have hp := triple_pos hm
    fin_cases i
    · exact mul_W B C hp .x
    · exact mul_W B C hp .y
    · exact mul_W B C hp .z
  label i := ![xp i,yp i,zp i]
  positive i := triple_ne (bounds i).2.1
  basis := W_basis B C

theorem agree_low (u : Images 3 (radicalDim H)) (h : 0 < p+q+r) (hx : p < 2) :
    (words B C).Agree u ![p,q,r] := by
  by_cases hu : p+q+r ≤ 3
  · obtain ⟨h1,h2,h3⟩ := tag_ok hx h hu
    have hi := (words B C).agree_label u (tag p q r)
    change (words B C).Agree u ![xp (tag p q r),yp (tag p q r),zp (tag p q r)] at hi
    rwa [h1,h2,h3] at hi
  exact (words B C).agree_high (mem B C).2.2.2.1 u
    (by rw [degree_three]; exact (not_le.mp hu : 3 < _))

theorem quadratic (u : Images 3 (radicalDim H)) (h : (words B C).Agree u ![2,0,0]) :
    ∀ v, v ≠ 0 → (words B C).Agree u v := by
  rw [triple_forall]
  intro p q r hp
  by_cases hx : p < 2
  · exact agree_low B C u hp hx
  by_cases hd : 3 < p+q+r
  · exact (words B C).agree_high (mem B C).2.2.2.1 u (by rw [degree_three]; exact hd)
  by_cases hz : 0 < p-2+q+r
  · have he : ![p,q,r] = ![2,0,0] + ![p-2,q,r] := by
      rw [add_three,Nat.add_sub_of_le (by omega : 2 ≤ p),zero_add,zero_add]
    rw [he]
    apply (words B C).reduce (triple_ne (by decide)) (triple_ne hz) h
    intro S hs
    have hm (i j : ℕ) (hij : 0 < i+j) : M B 0 i j ∈ S := by
      rw [← reduce B C (q := i) (r := j) (.inl (by decide : 0 < 2))]
      apply hs ![0,i,j] (triple_ne (by omega)) (agree_low B C u (by omega) (by decide))
      rw [add_three]
      exact agree_low B C u (by omega) (by omega)
    rw [three_triple,W,if_neg (by decide : ¬2 < 2)]
    repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | exact hm _ _ (by decide)
  rw [show p = 2 by omega,show q = 0 by omega,show r = 0 by omega]
  exact h

def differential := (words B C).residual ![2,0,0]

theorem rank_eq : finrank ℂ (range (words B C).test) = finrank ℂ (range (differential B C)) :=
  (words B C).single_relation (triple_ne (by decide)) (quadratic B C)

theorem rank_upper : finrank ℂ (range (differential B C)) ≤ 12 := by
  have hr : finrank ℂ (powerFromOne (law B C) 1) = 12 :=
    (mem B C).2.2.2.2 1 (by decide)
  rw [← hr]
  apply rank_bound
  intro u
  obtain ⟨hw,hv⟩ := (words B C).filtration u (m := ![2,0,0]) (t := 1)
    (by rw [degree_three]; decide)
  rw [differential,Variation.Chart.residual,sub_apply,flip_apply]
  refine Submodule.sub_mem _ ((words B C).extend_filtered u (powers B C 1) ?_ hw) hv
  intro i hi
  change 1 ≤ xp i + yp i + zp i - 1 at hi
  change 1 < Variation.degree ![xp i,yp i,zp i]
  rw [degree_three]
  omega

end FiniteHilbert.Eleven
