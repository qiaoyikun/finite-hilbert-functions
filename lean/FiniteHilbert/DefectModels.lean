import FiniteHilbert.DefectPowers

/-! The word table and its equation give exactly the same local models. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

variable {p q r : ℕ} {A : LocalModel} {x y z : A.carrier} {C : Coeff} (B : Frame)
local notation "φ" => algebraMap ℂ A.carrier

def Eqn (C : Coeff) (A : LocalModel) (x y z : A.carrier) :=
  let f := algebraMap ℂ A.carrier
  x^2 + f C.i*y^2 + f C.j*z^2 = f C.a*y^3 + 3*f C.c*y*z^2 + f C.d*z^3

def Pres (A : LocalModel) (C : Coeff) := ∃ x y z, Gen A x y z ∧ Eqn C A x y z

def read (A : LocalModel) (x y z : A.carrier) :=
  B.constr ℂ (fun i ↦ x^(xp i)*y^(yp i)*z^(zp i))

theorem read_basis (A : LocalModel) (x y z : A.carrier) (i) :
    read B A x y z (B i) = x^(xp i)*y^(yp i)*z^(zp i) := Basis.constr_basis _ _ _ _

theorem read_M (g : Gen A x y z) (hn : maximal A^4 = ⊥) (hp : p < 2)
    (h : 0 < p+q+r) : read B A x y z (M B p q r) = x^p*y^q*z^r := by
  by_cases hu : p+q+r ≤ 3
  · obtain ⟨h1,h2,h3⟩ := tag_ok hp h hu
    rw [M,if_pos hu,read_basis,h1,h2,h3]
  have hh : x^p*y^q*z^r ∈ maximal A^(p+q+r) := by
    rw [pow_add,pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _)
      (Ideal.pow_mem_pow g.mid _)) (Ideal.pow_mem_pow g.right _)
  rw [M_stop B (by omega),map_zero]
  exact (Ideal.mem_bot.mp ((Ideal.pow_le_pow_right (by omega : 4 ≤ p+q+r)).trans hn.le hh)).symm

theorem read_W (g : Gen A x y z) (hn : maximal A^4 = ⊥) (he : Eqn C A x y z)
    (hp : p ≤ 2) (h : 0 < p+q+r) :
    read B A x y z (W B C p q r) = x^p*y^q*z^r := by
  by_cases hx : p < 2
  · rw [W,if_pos hx,read_M _ g hn hx h]
  obtain rfl : p = 2 := by omega
  rw [W,if_neg hx]
  simp only [map_add,map_smul]
  rw [read_M B g hn (by decide) (by omega),read_M B g hn (by decide) (by omega),
    read_M B g hn (by decide) (by omega),read_M B g hn (by decide) (by omega),
    read_M B g hn (by decide) (by omega)]
  simp only [show 2-2 = (0 : ℕ) by decide,pow_zero,one_mul,Algebra.smul_def,map_neg,map_mul,
    map_ofNat,pow_add]
  unfold Eqn at he
  dsimp only at he
  linear_combination -y^q*z^r*he

theorem Pres.models (h : Pres A C) (ha : HasHilbert A H) : ModelsLaw A (law B C) := by
  obtain ⟨x,y,z,g,he⟩ := h
  refine Words.models_triple ha g B (read B A x y z) ?_ ?_ ?_ ?_ ?_
  · exact ⟨B .x,by simp [read_basis,xp,yp,zp]⟩
  · exact ⟨B .y,by simp [read_basis,xp,yp,zp]⟩
  · exact ⟨B .z,by simp [read_basis,xp,yp,zp]⟩
  · intro i
    rw [read_basis]
    have hm : x^(xp i)*y^(yp i)*z^(zp i) ∈ maximal A^(size i) := by
      rw [size,pow_add,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _)
        (Ideal.pow_mem_pow g.mid _)) (Ideal.pow_mem_pow g.right _)
    exact Ideal.pow_le_self (bounds i).2.1.ne' hm
  intro i j
  have h := (bounds i).2.1
  unfold size at h
  have hi := (bounds i).1
  have hj := (bounds j).1
  rw [law_basis,read_W B g ha.2.2.1 he (by omega) (by omega),read_basis,read_basis,
    pow_add,pow_add,pow_add]
  ring

theorem map_words (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier)
    (hf : ∀ u v, f (law B C u v) = f u * f v) (p q r : ℕ) (h : 0 < p+q+r) :
    f (W B C p q r) = f (B .x)^p*f (B .y)^q*f (B .z)^r := by
  generalize hs : p+q+r = n at h
  induction n,h using Nat.le_induction generalizing p q r with
  | base =>
    rcases (by omega : (p = 1 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨
      (p = 0 ∧ q = 0 ∧ r = 1)) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        simp only [pow_zero,pow_one,one_mul,mul_one] <;> rfl
  | succ n hn ih =>
    have step (i j k : ℕ) (l : Key) (hl : i+j+k = n) :
        f (W B C (i+xp l) (j+yp l) (k+zp l)) = f (B .x)^i*f (B .y)^j*f (B .z)^k*f (B l) := by
      rw [← mul_W B C (by omega),hf,ih _ _ _ hl]
    rcases p with _|p
    · rcases q with _|q
      · rcases r with _|r
        · omega
        exact (step 0 0 r .z (by omega)).trans (by rw [pow_succ,← mul_assoc])
      exact (step 0 q r .y (by omega)).trans (by rw [pow_succ,mul_right_comm,← mul_assoc])
    exact (step p q r .x (by omega)).trans (by
      rw [pow_succ,mul_right_comm _ (f (B .z)^r),mul_right_comm _ (f (B .y)^q)])

theorem W_xx (C : Coeff) : W B C 2 0 0 =
    (-C.i) • W B C 0 2 0 + (-C.j) • W B C 0 0 2 +
      C.a • W B C 0 3 0 + (3*C.c) • W B C 0 1 2 + C.d • W B C 0 0 3 := rfl

theorem of_models (h : ModelsLaw A (law B C)) : Pres A C := by
  obtain ⟨f,_,hr,hf⟩ := h
  let x := f (B .x)
  let y := f (B .y)
  let z := f (B .z)
  have hw := map_words (C := C) B f hf
  have hg : Gen A x y z := by
    apply Words.triple B f hr
    intro i
    rw [← W_basis B C i,hw _ _ _ (bounds i).2.1]
    let I := Ideal.span ({x,y,z} : Set A.carrier)
    have hm : x^(xp i)*y^(yp i)*z^(zp i) ∈ I^(size i) := by
      rw [size,pow_add,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (show x ∈ I from Ideal.subset_span (by simp)) _)
        (Ideal.pow_mem_pow (show y ∈ I from Ideal.subset_span (by simp)) _))
        (Ideal.pow_mem_pow (show z ∈ I from Ideal.subset_span (by simp)) _)
    exact Ideal.pow_le_self (bounds i).2.1.ne' hm
  have hw' (p q r : ℕ) (h : 0 < p+q+r) : f (W B C p q r) = x^p*y^q*z^r := hw p q r h
  have hh := hw' 2 0 0 (by decide)
  rw [W_xx] at hh
  simp only [map_add,map_smul,hw' 0 2 0 (by decide),hw' 0 0 2 (by decide),
    hw' 0 3 0 (by decide),hw' 0 1 2 (by decide),hw' 0 0 3 (by decide),
    pow_zero,pow_one,one_mul,mul_one] at hh
  simp only [Algebra.smul_def,map_neg,map_mul,map_ofNat] at hh
  refine ⟨x,y,z,hg,?_⟩
  dsimp only [Eqn]
  linear_combination -hh

end FiniteHilbert.Eleven
