import FiniteHilbert.ScalarTable
import HilbertModality.BinaryFinite

/-! Passing between the monomial basis and generators of a local algebra. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert

namespace Words

variable {ι : Type} [Fintype ι] {A : LocalModel} {x y : A.carrier}
  {H : HF} {β : Law (radicalDim H)}

theorem models_pair (ha : HasHilbert A H) (g : Gen A x y)
    (B : Basis ι ℂ (Vec (radicalDim H))) (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier)
    (hx : x ∈ LinearMap.range f) (hy : y ∈ LinearMap.range f)
    (hb : ∀ i, f (B i) ∈ maximal A)
    (hm : ∀ i j, f (β (B i) (B j)) = f (B i)*f (B j)) : ModelsLaw A β := by
  apply models B f _ (by simp [ha.power_rank,radicalDim]) hm
  have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  apply le_antisymm
  · rw [he, Submodule.span_le, powerSpace, pow_one]
    rintro _ ⟨i,rfl⟩
    exact hb i
  apply g.span ha.2.2.1 _ hx hy
  apply Submodule.mul_le.mp
  conv_lhs => rw [he, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  exact ⟨_,hm i j⟩

end Words

namespace ScalarTail

structure Presented (A : LocalModel) (x y : A.carrier) (e d : ℕ) (c : Coeff) : Prop where
  gen : Gen A x y
  nil : maximal A^(e+1) = ⊥
  top : ∀ p q : ℕ, 0 < q → p+q = d → x^p*y^q = c q • x^e

variable {e d m p q : ℕ} {A : LocalModel} {x y : A.carrier} {c : Coeff}
  (B : Frame e d m)

def read (A : LocalModel) (x y : A.carrier) :=
  B.constr ℂ (fun i ↦ x^(xp i)*y^(yp i))

theorem read_basis (A : LocalModel) (x y : A.carrier) (i) :
    read B A x y (B i) = x^(xp i)*y^(yp i) := Basis.constr_basis _ _ _ _

namespace Presented

variable (w : Presented A x y e d c)
include w

theorem vanish (hd : 1 ≤ d) (hq : 0 < q) (hl : d < p+q) : x^p*y^q = 0 := by
  obtain ⟨hx,hy⟩ := w.gen.vanish w.nil
  rcases le_or_gt q d with hi|hi
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : d-q+1 ≤ p)
    rw [hr,pow_add,mul_right_comm,pow_succ,mul_right_comm _ x (y^q),
      w.top _ _ hq (Nat.sub_add_cancel hi),smul_mul_assoc,← pow_succ,hx,smul_zero,zero_mul]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
  have he := w.top 0 d hd (Nat.zero_add _)
  rw [pow_zero,one_mul] at he
  rw [hr,pow_add,pow_succ,he,smul_mul_assoc,hy,smul_zero,zero_mul,mul_zero]

theorem readP (hp : 0 < p) : read B A x y (P B p) = x^p := by
  rcases le_or_gt p e with h|h
  · rw [P,dif_pos ⟨hp,h⟩,read_basis,xp,yp,pow_zero,mul_one,Nat.sub_add_cancel hp]
  rw [P_stop B h,map_zero,pow_eq_zero_of_le h (w.gen.vanish w.nil).1]

theorem readW (hd : 2 ≤ d) (he : d ≤ e) (hp : 0 < p+q) :
    read B A x y (W B c p q) = x^p*y^q := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero,w.readP B (by omega : 0 < p),pow_zero,mul_one]
  rcases lt_trichotomy (p+q) d with h|h|h
  · rw [W_mixed B c hq h,read_basis,xp_mixed,yp_mixed]
  · rw [W_edge B c hq h,map_smul,w.readP B (by omega),w.top _ _ hq h]
  rw [W_stop B c hq h,map_zero,w.vanish (by omega) hq h]

theorem models {H : HF} (B : Frame e d (radicalDim H)) (ha : HasHilbert A H)
    (hd : 2 ≤ d) (he : d ≤ e) : ModelsLaw A (law B c) := by
  refine Words.models_pair ha w.gen B (read B A x y) ?_ ?_ ?_ ?_
  · exact ⟨P B 1, by rw [w.readP B (by decide),pow_one]⟩
  · exact ⟨W B c 0 1,by rw [w.readW B hd he (by decide),pow_zero,pow_one,one_mul]⟩
  · intro i
    rw [read_basis]
    have h : x^(xp i)*y^(yp i) ∈ maximal A^(xp i+yp i) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow w.gen.left _) (Ideal.pow_mem_pow w.gen.right _)
    exact Ideal.pow_le_self (pos i).ne' h
  intro i j
  rw [law_basis,w.readW B hd he (by have := pos i; omega),read_basis,read_basis,
    pow_add,pow_add,mul_mul_mul_comm]

end Presented

/-- A specified realization sends the two coordinate vectors to a presented pair. -/
theorem of_coordinates (hd : 2 ≤ d) (he : d ≤ e) (hn : maximal A^(e+1) = ⊥)
    {f : Vec m →ₗ[ℂ] A.carrier} (hr : LinearMap.range f = powerSpace A 1)
    (hf : ∀ u v, f (law B c u v) = f u * f v) :
    Presented A (f (P B 1)) (f (W B c 0 1)) e d c := by
  rw [← W_zero B c]
  let x := f (W B c 1 0)
  let y := f (W B c 0 1)
  have hw (p q : ℕ) (hpq : 0 < p+q) : f (W B c p q) = x^p*y^q := by
    induction p generalizing q with
    | zero =>
      rw [pow_zero,one_mul]
      have hq : 1 ≤ q := by omega
      clear hpq
      induction q,hq using Nat.le_induction with
      | base => rw [pow_one]
      | succ q hq ih =>
        rw [← mul B c hd he (by omega : 0 < 0+q) (by decide : 0 < 0+1),hf,ih,pow_succ]
    | succ p ih =>
      by_cases h : 0 < p+q
      · rw [show W B c (p+1) q = law B c (W B c p q) (W B c 1 0) from
          (mul B c hd he h (by decide : 0 < 1+0)).symm,hf,ih _ h,pow_succ,mul_right_comm]
      obtain ⟨rfl,rfl⟩ := show p = 0 ∧ q = 0 by omega
      rw [pow_zero,mul_one,pow_one]
  have hm (v : Vec m) : f v ∈ maximal A := by
    have hv : f v ∈ LinearMap.range f := ⟨v,rfl⟩
    rw [hr,powerSpace,pow_one] at hv
    exact hv
  change Presented A x y e d c
  refine ⟨⟨hm _,hm _,?_⟩,hn,?_⟩
  · intro z hz
    apply Ideal.mem_span_pair.mp
    let I := Ideal.span ({x,y} : Set A.carrier)
    have hh : LinearMap.range f ≤ I.restrictScalars ℂ := by
      rw [LinearMap.range_eq_map,← B.span_eq,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [← W_basis B c i,hw _ _ (pos i)]
      by_cases h : xp i = 0
      · have hq : yp i ≠ 0 := by have := pos i; omega
        exact Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I
          (show y ∈ I from Ideal.subset_span (by simp)) _ (Nat.pos_of_ne_zero hq))
      exact Ideal.mul_mem_right _ I (Ideal.pow_mem_of_mem I
        (show x ∈ I from Ideal.subset_span (by simp)) _ (Nat.pos_of_ne_zero h))
    rw [hr,powerSpace,pow_one] at hh
    exact hh hz
  intro p q hq heq
  have hx := hw e 0 (by omega)
  rw [W_zero, pow_zero, mul_one] at hx
  rw [← hw _ _ (by omega : 0 < p+q), W_edge B c hq heq, map_smul, hx]

theorem of_models (hd : 2 ≤ d) (he : d ≤ e) (hn : maximal A^(e+1) = ⊥)
    (h : ModelsLaw A (law B c)) : ∃ x y, Presented A x y e d c := by
  obtain ⟨f,_,hr,hf⟩ := h
  exact ⟨_,_,of_coordinates B hd he hn hr hf⟩

theorem mem_of_one {H : HF} (B : Frame e d (radicalDim H)) (hd : 2 ≤ d) (he : d ≤ e)
    (hm : law B c ∈ X H) (c' : Coeff) : law B c' ∈ X H := by
  obtain ⟨hw,_,_,hn,hr⟩ := hm
  refine ⟨hw,comm _ _,assoc B c' hd he,?_,?_⟩
  · rwa [powers B c' hd he,← powers B c hd he]
  intro t ht
  rw [powers B c' hd he,← powers B c hd he,hr t ht]

end ScalarTail
end FiniteHilbert
