import FiniteHilbert.RelationReduction
import FiniteHilbert.EightTable

/-!
# Differentiating a principal cubic relation

A monic relation for y³ also gives every relation with higher y-degree.
Its differential takes values in the third power of the radical.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Eight
open Variation

variable {e m p q : ℕ} (B : Frame e m) (D : Coeff)

def words : Variation.Chart (law B D) (two (W B D)) B :=
  pairChart B _ _ xp yp (comm B D) (assoc B D) (mul B D) (fun i ↦ (bounds i).1) (word B D)

theorem end_power : powerFromOne (law B D) e = ⊥ := by
  rw [powers,Words.layer]
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have h := (bounds i).2.1
  change e ≤ size i - 1 at hi
  have h' := (bounds i).1
  omega

theorem agree_low (u : Images 2 m) (h : 0 < p+q) (hq : q < 3) :
    (words B D).Agree u ![p,q] := by
  by_cases hl : p+q ≤ e
  · let hh := And.intro h (And.intro hl hq)
    have hi := (words B D).agree_label u (index hh)
    change (words B D).Agree u ![xp (index hh),yp (index hh)] at hi
    rwa [(index_ok hh).1,(index_ok hh).2] at hi
  exact (words B D).agree_high (end_power B D) u (by rw [degree_two]; omega)

theorem single_cubic (u : Images 2 m) (h : (words B D).Agree u ![0,3]) :
    ∀ v, v ≠ 0 → (words B D).Agree u v := by
  rw [pair_forall]
  intro p q
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    intro hp
    by_cases hl : q < 3
    · exact agree_low B D u hp hl
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
    by_cases hz : 0 < p+q
    · have he : ![p,q+3] = ![0,3] + ![p,q] := by rw [add_two,zero_add,add_comm 3]
      rw [he]
      apply (words B D).reduce (pair_ne (by decide)) (pair_ne hz) h
      intro S hs
      have hm (i j : ℕ) (hij : 0 < i+j) (hj : j < 3) : W B D i j ∈ S := by
        apply hs ![i,j] (pair_ne hij) (agree_low B D u hij hj)
        rw [add_two]
        exact ih _ (by omega) _ (by omega)
      rw [two_pair,show (3 : ℕ) = 0+3 from rfl,high]
      repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem |
        exact hm _ _ (by decide) (by decide)
    rw [show p = 0 by omega,show q = 0 by omega]
    exact h

theorem cubic_rank :
    finrank ℂ (range (words B D).test) = finrank ℂ (range ((words B D).residual ![0,3])) :=
  (words B D).single_relation (pair_ne (by decide)) (single_cubic B D)

theorem rank_upper :
    finrank ℂ (range (words B D).test) ≤ finrank ℂ (powerFromOne (law B D) 2) := by
  rw [cubic_rank]
  apply rank_bound
  intro u
  obtain ⟨hw,hv⟩ := (words B D).filtration u (m := ![0,3]) (t := 2)
    (by rw [degree_two]; decide)
  rw [Variation.Chart.residual,sub_apply,flip_apply]
  refine Submodule.sub_mem _ ((words B D).extend_filtered u (powers B D 2) ?_ hw) hv
  intro i hi
  change 2 ≤ xp i + yp i - 1 at hi
  change 2 < Variation.degree ![xp i,yp i]
  rw [degree_two]
  omega

theorem rank_lower (hz : W B D 0 3 = 0) :
    e-2 ≤ finrank ℂ (range (words B D).test) := by
  let f (i : Fin (e-2)) := index (e := e) (p := i.val+1) (q := 2) ⟨by omega,by omega,by decide⟩
  have fx (i : Fin (e-2)) : xp (f i) = i.val+1 := (index_ok _).1
  have fy (i : Fin (e-2)) : yp (f i) = 2 := (index_ok _).2
  have hi : Function.Injective f := by
    intro i j he
    have hh := congrArg xp he
    rw [fx,fx] at hh
    exact Fin.ext (by omega)
  rw [cubic_rank,← Fintype.card_fin (e-2)]
  apply Variation.Chart.basis_lower B f hi
  intro i
  refine ⟨![0,(-1/3 : ℂ) • W B D (i.val+1) 0],?_⟩
  rw [Variation.Chart.residual,sub_apply,flip_apply,two_pair,hz,map_zero,
    vary_two _ _ _ (by decide)]
  simp only [Nat.cast_zero,zero_smul,zero_add,Nat.reduceSub,Matrix.cons_val_one,
    Matrix.cons_val_zero,map_smul]
  rw [mul B D (by decide) (by omega),zero_add,add_zero,← word B D (f i),fx,fy]
  module

end FiniteHilbert.Eight
