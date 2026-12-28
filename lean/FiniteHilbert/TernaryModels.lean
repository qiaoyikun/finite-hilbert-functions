import FiniteHilbert.TernaryPowers

/-! Interpreting the companion's ternary presentation in the word basis. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Twelve
open Spine

variable {e m p q r : ℕ} {A : LocalModel} {x y z : A.carrier}
  {C : Pair} (B : BasisAt e m)

def read (A : LocalModel) (x y z : A.carrier) :=
  B.constr ℂ (fun i ↦ x^(xp i)*y^(yp i)*z^(zp i))

theorem read_basis (A : LocalModel) (x y z : A.carrier) (i) :
    read B A x y z (B i) = x^(xp i)*y^(yp i)*z^(zp i) := Basis.constr_basis _ _ _ _

abbrev Pres (A : LocalModel) (e : ℕ) (x y z : A.carrier) (C : Pair) :=
  Table A e x y z C.a C.b C.c C.d C.u C.v C.w

namespace Pres

variable (h : Pres A e x y z C) (hn : maximal A^(e+1) = ⊥)
include h

theorem edge (hm : 0 < q+r) (hl : p+q+r = 3) :
    x^p*y^q*z^r = C.entry q r • x^e := by
  rcases (by omega : p = 2 ∨ p = 1 ∨ p = 0) with rfl|rfl|rfl
  · rcases (by omega : q = 1 ∧ r = 0 ∨ q = 0 ∧ r = 1) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Pair.entry,h.xy,h.xz]
  · rcases (by omega : q = 2 ∧ r = 0 ∨ q = 1 ∧ r = 1 ∨ q = 0 ∧ r = 2) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Pair.entry,Algebra.smul_def,h.xyy,h.xyz,h.xzz]
  rcases (by omega : q = 3 ∧ r = 0 ∨ q = 2 ∧ r = 1 ∨ q = 1 ∧ r = 2 ∨ q = 0 ∧ r = 3) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Pair.entry,Algebra.smul_def,h.yyy,h.yyz,h.yzz,h.zzz]

include hn

theorem kill (v : A.carrier) (hv : v ∈ maximal A) : x^e*v = 0 := by
  have hm : x^e*v ∈ maximal A^(e+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) hv
  rwa [hn,Ideal.mem_bot] at hm

theorem stop (hm : 0 < q+r) (hl : 3 < p+q+r) : x^p*y^q*z^r = 0 := by
  have hz {p q r : ℕ} (hm : 0 < q+r) (hl : 3 ≤ p+q+r)
      (v : A.carrier) (hv : v ∈ maximal A) : x^p*y^q*z^r*v = 0 := by
    generalize hs : p+q+r = n at hl
    induction n,hl using Nat.le_induction generalizing p q r with
    | base => rw [h.edge hm hs,smul_mul_assoc,h.kill hn v hv,smul_zero]
    | succ n hn' ih =>
      rcases p with _|p
      · rcases q with _|q
        · rcases r with _|r
          · omega
          rw [pow_succ,← mul_assoc,mul_right_comm,ih (by omega) (by omega),zero_mul]
        rw [pow_succ y q,← mul_assoc,mul_right_comm _ y (z^r),mul_right_comm _ y v,
          ih (by omega) (by omega),zero_mul]
      rw [pow_succ x p,mul_right_comm _ x (y^q),mul_right_comm _ x (z^r),mul_right_comm _ x v,
        ih (by omega) (by omega),zero_mul]
  rcases p with _|p
  · rcases q with _|q
    · rcases r with _|r
      · omega
      rw [pow_succ,← mul_assoc]
      exact hz (by omega) (by omega) _ h.gen.right
    rw [pow_succ y q,← mul_assoc,mul_right_comm _ y (z^r)]
    exact hz (by omega) (by omega) _ h.gen.mid
  rw [pow_succ x p,mul_right_comm _ x (y^q),mul_right_comm _ x (z^r)]
  exact hz (by omega) (by omega) _ h.gen.left

theorem readP (hp : 0 < p) : read B A x y z (P B p) = x^p := by
  rcases le_or_gt p e with hu|hu
  · rw [P,dif_pos ⟨hp,hu⟩,read_basis,xp,yp,zp,pow_zero,pow_zero,mul_one,mul_one,
      Nat.sub_add_cancel hp]
  have hx : x^(e+1) = 0 := by rw [pow_succ,h.kill hn x h.gen.left]
  rw [P_stop B hu,map_zero,pow_eq_zero_of_le hu hx]

theorem readW (he : 4 ≤ e) (hp : 0 < p+q+r) :
    read B A x y z (W B C p q r) = x^p*y^q*z^r := by
  by_cases hm : 0 < q+r
  · rcases lt_trichotomy (p+q+r) 3 with hl | hl | hl
    · obtain ⟨hx,hy,hz⟩ := tag_ok (e := e) hm hl
      rw [W_low B C hm hl,read_basis,hx,hy,hz]
    · rw [W_edge B C hm hl,map_smul,h.readP B hn (by omega),h.edge hm hl]
    rw [W_stop B C hm hl,map_zero,h.stop hn hm hl]
  rw [show q = 0 by omega,show r = 0 by omega,W_pure,h.readP B hn (by omega),
    pow_zero,pow_zero,mul_one,mul_one]

theorem models {H : HF} (B : BasisAt e (radicalDim H)) (ha : HasHilbert A H)
    (he : 4 ≤ e) : ModelsLaw A (law B C) := by
  refine Words.models_triple ha h.gen B (read B A x y z) ?_ ?_ ?_ ?_ ?_
  · exact ⟨P B 1,by rw [h.readP B hn (by decide),pow_one]⟩
  · exact ⟨B (.inr .y),by simp [read_basis,xp,yp,zp]⟩
  · exact ⟨B (.inr .z),by simp [read_basis,xp,yp,zp]⟩
  · intro i
    rw [read_basis]
    have hm : x^(xp i)*y^(yp i)*z^(zp i) ∈ maximal A^(size i) := by
      rw [size,pow_add,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _)
        (Ideal.pow_mem_pow h.gen.mid _)) (Ideal.pow_mem_pow h.gen.right _)
    exact Ideal.pow_le_self (pos i).ne' hm
  intro i j
  have hi := pos i
  unfold size at hi
  rw [law_basis,h.readW B hn he (by omega),read_basis,read_basis,pow_add,pow_add,pow_add]
  ring

end Pres

theorem Pair.Has.models {H : HF} (B : BasisAt e (radicalDim H)) (ha : HasHilbert A H)
    (hn : maximal A^(e+1) = ⊥) (he : 4 ≤ e) (w : C.Has A e) : ModelsLaw A (law B C) := by
  obtain ⟨x,y,z,h⟩ := w
  exact Pres.models (C := C) h hn B ha he

theorem of_models (he : 4 ≤ e) (h : ModelsLaw A (law B C)) : C.Has A e := by
  obtain ⟨f,_,hr,hf⟩ := h
  let x := f (W B C 1 0 0)
  let y := f (W B C 0 1 0)
  let z := f (W B C 0 0 1)
  have hw (p q r : ℕ) (h : 0 < p+q+r) : f (W B C p q r) = x^p*y^q*z^r := by
    generalize hs : p+q+r = n at h
    induction n,h using Nat.le_induction generalizing p q r with
    | base =>
      rcases (by omega : (p = 1 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨
        (p = 0 ∧ q = 0 ∧ r = 1)) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
          simp [x,y,z]
    | succ n hn ih =>
      rcases p with _|p
      · rcases q with _|q
        · rcases r with _|r
          · omega
          rw [← mul B C he (by omega : 0 < 0+0+r) (by decide : 0 < 0+0+1),hf,
            ih _ _ _ (by omega),pow_succ,← mul_assoc]
        have h' := mul B C he (by omega : 0 < 0+q+r) (by decide : 0 < 0+1+0)
        rw [Nat.add_zero r] at h'
        rw [← h',hf,ih _ _ _ (by omega),pow_succ,mul_right_comm,← mul_assoc]
      have h' := mul B C he (by omega : 0 < p+q+r) (by decide : 0 < 1+0+0)
      rw [Nat.add_zero q,Nat.add_zero r] at h'
      rw [← h',hf,ih _ _ _ (by omega),pow_succ,mul_right_comm,mul_right_comm _ _ (y^q)]
  have hg : Gen A x y z := by
    apply Words.triple B f hr
    intro i
    rw [← W_basis B C i,hw _ _ _ (pos i)]
    let I := Ideal.span ({x,y,z} : Set A.carrier)
    have hm : x^(xp i)*y^(yp i)*z^(zp i) ∈ I^(size i) := by
      rw [size,pow_add,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (show x ∈ I from Ideal.subset_span (by simp)) _)
        (Ideal.pow_mem_pow (show y ∈ I from Ideal.subset_span (by simp)) _))
        (Ideal.pow_mem_pow (show z ∈ I from Ideal.subset_span (by simp)) _)
    exact Ideal.pow_le_self (pos i).ne' hm
  have hx := hw e 0 0 (by omega)
  rw [W_pure,pow_zero,pow_zero,mul_one,mul_one] at hx
  have top (p q r) (hm : 0 < q+r) (hl : p+q+r = 3) :
      x^p*y^q*z^r = algebraMap ℂ A.carrier (C.entry q r)*x^e := by
    rw [← hw p q r (by omega),W_edge B C hm hl,map_smul,hx,Algebra.smul_def]
  refine ⟨x,y,z,hg,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Pair.entry] using top 2 1 0 (by decide) rfl
  · simpa [Pair.entry] using top 2 0 1 (by decide) rfl
  · simpa [Pair.entry] using top 0 3 0 (by decide) rfl
  · simpa [Pair.entry] using top 0 2 1 (by decide) rfl
  · simpa [Pair.entry] using top 0 1 2 (by decide) rfl
  · simpa [Pair.entry] using top 0 0 3 (by decide) rfl
  · simpa [Pair.entry] using top 1 2 0 (by decide) rfl
  · simpa [Pair.entry] using top 1 1 1 (by decide) rfl
  · simpa [Pair.entry] using top 1 0 2 (by decide) rfl

end FiniteHilbert.Twelve
