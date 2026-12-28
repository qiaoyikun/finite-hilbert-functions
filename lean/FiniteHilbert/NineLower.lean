import FiniteHilbert.NineVariation

/-!
# Independent equations at C₀

The variation of xz reaches the entire square, including w = xy.
The variation of x²y still reaches the entire cube when the first
equation is imposed.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Spine Variation

variable {s : ℕ} (B : FrameAt s)

def C_first := vary (table B 17) (word B 17) ![1,0,1]
def C_second := vary (table B 17) (word B 17) ![2,1,0]

theorem C_first_apply (v z : Vec (dim s)) :
    C_first B ![0,v,z] = table B 17 (P B 1) z := by
  rw [C_first,vary_coords _ _ _ (by decide)]
  norm_num [(letters B 17).1]
  rfl

theorem C_second_apply (v z : Vec (dim s)) :
    C_second B ![0,v,z] = table B 17 (P B 2) v := by
  rw [C_second,vary_coords _ _ _ (by decide)]
  norm_num [pure B 17 (by decide : 0 < 2)]

theorem C_first_image : powerFromOne (table B 17) 1 ≤ range (C_first B) := by
  rw [table,powers B _ (by omega) (valid_rep _ _),Words.layer,Submodule.span_le]
  rintro _ ⟨i|i,hi,rfl⟩
  · change 1 ≤ i.val at hi
    refine ⟨![0,0,P B i.val],?_⟩
    rw [C_first_apply,table,mul_P B _ (by decide) hi,Nat.add_comm 1 i.val,P_basis]
  change 1 ≤ wt (e := s+3) (.inr i) at hi
  cases i <;> simp only [wt] at hi <;> try omega
  refine ⟨![0,0,Y B],?_⟩
  rw [C_first_apply,table,Y,P_side B _ (by omega) (by decide)]
  simp [mixed,first,rep,W]

theorem C_second_image : powerFromOne (table B 17) 2 ≤
    (ker (C_first B)).map (C_second B) := by
  apply le_trans (tail B _ (by omega) (valid_rep (s+3) 17)).span
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change 3 ≤ j at hj
  refine ⟨![0,P B (j-2),0],mem_ker.mpr ?_,?_⟩
  · rw [C_first_apply,map_zero]
  rw [C_second_apply,table,mul_P B _ (by decide) (by omega),Nat.add_sub_of_le (by omega : 2 ≤ j)]

theorem C_zero : word B 17 ![2,1,0] = 0 := by
  rw [(words B 17).eval_mul 2 0 0 0 1 0 (by decide) (by decide),
    pure B 17 (by decide),(letters B 17).2.1,table,Y,P_kill _ _ (by omega) le_rfl]

theorem C_lower : 2*(s+2) ≤ finrank ℂ (range (C_chart B).test) := by
  apply le_trans _ ((C_chart B).lower ((C_first B).prod (C_second B)) ?_)
  · rw [rank_prod]
    have hh := Submodule.finrank_mono (C_first_image B)
    have ht := Submodule.finrank_mono (C_second_image B)
    rw [second_dim] at hh
    rw [tail_dim] at ht
    omega
  intro u hu
  have hz := hu _ (triple_ne (by decide : 0 < 1+0+1))
  have hy := hu _ (triple_ne (by decide : 0 < 2+1+0))
  rw [Chart.Agree,show word B 17 ![1,0,1] = 0 by simp [word_xz,rep],map_zero] at hz
  rw [Chart.Agree,C_zero,map_zero] at hy
  exact Prod.ext hz.symm hy.symm

end FiniteHilbert.Nine
