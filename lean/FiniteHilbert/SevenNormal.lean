import FiniteHilbert.SevenCodes
import HilbertModality.BinaryPowersChoice

/-! Recover the redundant leading coefficient and exhaust the diagrams using Seven.normal. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

open Binary Ternary
variable {A : LocalModel} {x y : A.carrier} {e : ℕ} {a b c d q : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem compatibility (hn : maximal A^(e+1) = ⊥) (he : 5 ≤ e)
    (ht : maximal A^e ≠ ⊥) (h : Binary.Seven.O A e a q b c) : b = a*q := by
  obtain ⟨x,y,g,h1,h2,h3,h4⟩ := h
  have hx : x^e ≠ 0 := by
    intro hz
    apply ht
    apply le_bot_iff.mp
    apply Lifting.powers g
    intro i j hij
    rw [Ideal.mem_bot]
    by_cases hj : j = 0
    · subst j;rw [pow_zero,mul_one,show i = e by omega,hz]
    by_cases hi : i = 0
    · subst i
      have hy : y^4 = 0 := by rw [h3,hz,mul_zero]
      rw [pow_eq_zero_of_le (by omega : 4 ≤ j) hy,mul_zero]
    by_cases hq : 3 ≤ i
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ j)
      rw [pow_add,pow_add,pow_one,mul_mul_mul_comm,
        show x^3*y = 0 by linear_combination x*h1+φ a*h2,zero_mul]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ i)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ j)
    rw [pow_add,pow_add,pow_one,mul_mul_mul_comm,h2,zero_mul]
  have hh : φ (b-a*q)*x^e = 0 := by
    rw [map_sub,map_mul]
    linear_combination -Binary.Seven.times g hn he h4 + y*h1 + φ a*h3
  by_contra hb
  exact hx (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb)).map φ).mul_right_eq_zero.mp hh)

variable {s : ℕ}

theorem normal (ha : HasHilbert A (F s)) (hs : s+5 ≠ 6) : Listed A (s+5) := by
  have hr : layerRank A 4 = 1 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 2 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree (F s) = s+5 := by simp [F,Binary.Seven.F,block,lastDegree]
  rw [hd] at hn he
  obtain ⟨x,y,h⟩ := Binary.generators ha
  obtain ⟨x,y,h,hx⟩ := Quartic.fourth h hn he (by omega)
  have hp := Scalar.principal (d := 3) h.left hn hr hx
  obtain ⟨y,hg,hm⟩ := Scalar.shear (d := 3) h hp
  have ht : finrank ℂ (powerSpace A (s+5)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+5) ([1,2,3,2] ++ List.replicate (s+2) 1)).sum = 1
    rw [show s+5 = ([1,2,3,2] : HF).length+(s+1) by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  have h0 : Binary.Seven.Frame A (s+5) x y := ⟨hg,hn,by omega,h3,hr,ht,hp,hm,hx,he⟩
  rcases Binary.Seven.normal h0 hs with
    ⟨b,c,hb,hc,hr⟩|⟨d,b,c,hd,hb,hc,hD⟩|⟨a,q,b,c,ha,hq,_,hc,hO⟩
  · exact listedR hn (by omega) hb hc hr
  · exact listedD hn (by omega) hd hb hc hD
  obtain rfl := compatibility hn (by omega) he hO
  exact listedO hn (by omega) ha hq hc hO

variable (B : FrameAt s)

def table (i : Fin 14) := law B (rep i)

theorem mem (hs : s+5 ≠ 6) {D : Data} (hD : Valid D) :
    law B D ∈ HilbertModality.X (F s) := by
  have hf : f7 (F s) = true := by
    simp [f7,F,Binary.Seven.F,block,List.replicate_succ]
    omega
  have ha : Admissible (F s) :=
    admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,hf]))
  obtain ⟨A,hA⟩ := ha.realizable
  obtain ⟨i,_,hi⟩ := normal hA hs
  have hm := hi.models B (by omega) (valid_rep i) hA
  exact mem_of_one _ (by omega) (valid_rep i) B (hm.mem_X hA) hD

theorem cover (hs : s+5 ≠ 6) (β) (h : β ∈ HilbertModality.X (F s)) :
    ∃ i, (s+5 = 5 → i ≠ 11) ∧ β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨i,hi,hp⟩ := normal ha hs
  exact ⟨i,hi,(isomorphic_iff_lawOrbit (hp.models B (by omega) (valid_rep i) ha)
      hm).mp ⟨AlgEquiv.refl⟩⟩

end FiniteHilbert.Seven
