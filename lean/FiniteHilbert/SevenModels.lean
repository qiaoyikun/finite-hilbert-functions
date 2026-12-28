import FiniteHilbert.SevenPowers

/-!
# From adapted generators to a law

The extra cubic is a linear combination of genuine words since Q ≠ 0.
Consequently the multiplication can be checked entirely on words.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

open Binary

variable {A : LocalModel} {x y r : A.carrier} {D : Data} {e m p q : ℕ}
local notation "φ" => algebraMap ℂ A.carrier

structure Presented (A : LocalModel) (e : ℕ) (D : Data) (x y r : A.carrier) : Prop where
  gen : Gen A x y
  cut : maximal A^(e+1) = ⊥
  zero : x^3*y = 0
  xxy : x^2*y = D.a • r + D.u • x^e
  xyy : x*y^2 = D.b • r + (D.a*D.d) • x^(e-1) + D.v • x^e
  yyy : y^3 = D.c • r + (D.b*D.d) • x^(e-1) + D.w • x^e
  ry : r*y = D.d • x^e

def Pres (A : LocalModel) (e : ℕ) (D : Data) := ∃ x y r, Presented A e D x y r

variable (B : BasisAt e m)

theorem by_words (he : 5 ≤ e) (hD : Valid D) {U : Submodule ℂ (Vec m)}
    (h : ∀ i j, 0 < i+j → W B D i j ∈ U) (v : Vec m) : v ∈ U := by
  suffices ⊤ ≤ U from this Submodule.mem_top
  rw [← B.span_eq,Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  by_cases ha : a = .inr .r
  · subst a
    refine R_mem B hD (fun _ _ _ _ ↦ h _ _ (by omega)) ?_ ?_
    · rw [← W_pure B D];exact h _ _ (by omega)
    rw [X,← W_pure B D];exact h _ _ (by omega)
  rw [← W_basis _ D _ ha]
  exact h _ _ (pos a)

def read (A : LocalModel) (x y r : A.carrier) :=
  B.constr ℂ fun i ↦ if i = .inr .r then r else x^(xp i)*y^(yp i)

theorem read_basis (A : LocalModel) (x y r : A.carrier) (i : Key e) (hi : i ≠ .inr .r) :
    read B A x y r (B i) = x^(xp i)*y^(yp i) := by rw [read,Basis.constr_basis,if_neg hi]

namespace Presented
variable (h : Presented A e D x y r)
include h

theorem read_P (hp : 0 < p) : read B A x y r (P B p) = x^p := by
  rcases le_or_gt p e with hu|hu
  · rw [P,dif_pos ⟨hp,hu⟩,read_basis _ _ _ _ _ _ (by simp),xp,yp,
      Nat.sub_add_cancel hp,pow_zero,mul_one]
  rw [P_stop B hu,map_zero,pow_eq_zero_of_le hu (h.gen.vanish h.cut).1]

theorem high (hp : 3 ≤ p) (hq : 0 < q) : x^p*y^q = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [pow_add,pow_add,pow_one,mul_mul_mul_comm,h.zero,zero_mul]

theorem fourth (he : 5 ≤ e) (hq : 0 < q) (ht : p+q = 4) :
    x^p*y^q = (D.Q (q-1)*D.d) • x^e := by
  have hv := h.high (p := e-1) (q := 1) (by omega) one_pos
  rw [pow_one] at hv
  have hx := (h.gen.vanish h.cut).2
  rcases (by omega : (p=3 ∧ q=1) ∨ (p=2 ∧ q=2) ∨ (p=1 ∧ q=3) ∨ (p=0 ∧ q=4)) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [h.zero,Data.Q]
  · rw [pow_succ y 1,pow_one,← mul_assoc,h.xxy]
    simp [add_mul,smul_mul_assoc,h.ry,hx,smul_smul,Data.Q]
  · rw [pow_one,pow_succ y 2,← mul_assoc,h.xyy]
    simp [add_mul,smul_mul_assoc,h.ry,hx,hv,smul_smul,Data.Q]
  rw [pow_zero,one_mul,pow_succ,h.yyy]
  simp [add_mul,smul_mul_assoc,h.ry,hx,hv,smul_smul,Data.Q]

theorem stop (he : 5 ≤ e) (hq : 0 < q) (ht : 4 < p+q) : x^p*y^q = 0 := by
  by_cases hp : 3 ≤ p
  · exact h.high hp hq
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 4-p+1 ≤ q by omega)
  rw [hi,pow_add,← mul_assoc,pow_succ y (4-p),← mul_assoc,h.fourth he (by omega)
    (by omega),smul_mul_assoc,(h.gen.vanish h.cut).2,smul_zero,zero_mul]

theorem read_W (he : 5 ≤ e) (hp : 0 < p+q) :
    read B A x y r (W B D p q) = x^p*y^q := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_pure,h.read_P B (by omega),pow_zero,mul_one]
  rcases lt_trichotomy (p+q) 3 with ht|ht|ht
  · obtain ⟨hx,hy,hn⟩ := tag_ok (e := e) hq ht
    rw [W_low _ _ hq ht,read_basis _ _ _ _ _ _ (by simpa),hx,hy]
  · have hr : read B A x y r (R B) = r := by rw [R,read,Basis.constr_basis,if_pos rfl]
    rw [W_three B D hq ht,map_add,map_add,map_smul,map_smul,map_smul,hr,h.read_P B (by omega),
      X,h.read_P B (by omega)]
    rcases (by omega : (p=2 ∧ q=1) ∨ (p=1 ∧ q=2) ∨ (p=0 ∧ q=3)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Data.Q,Data.U,h.xxy,h.xyy,h.yyy]
  rcases eq_or_lt_of_le (show 4 ≤ p+q from ht) with hl|hl
  · rw [W_four _ _ hq hl.symm,map_smul,X,h.read_P B (by omega),h.fourth he hq hl.symm]
  rw [W_stop _ _ hq hl,map_zero,h.stop he hq hl]

end Presented
theorem word_ext (he : 5 ≤ e) (hD : Valid D) (f g : Vec m →ₗ[ℂ] A.carrier)
    (h : ∀ i j, 0 < i+j → f (W B D i j) = g (W B D i j)) (v : Vec m) :
    f v = g v := by
  have hu : v ∈ LinearMap.ker (f-g) := by
    apply by_words B he hD _ v
    intro i j hij
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact h i j hij
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hu)

theorem Pres.models {H : HF} (B : BasisAt e (radicalDim H)) (he : 5 ≤ e) (hD : Valid D)
    (h : Pres A e D) (ha : HasHilbert A H) : ModelsLaw A (law B D) := by
  obtain ⟨x,y,r,h⟩ := h
  let L := read B A x y r
  have hl (i j) (hi : 0 < i+j) : L (W B D i j) = x^i*y^j := h.read_W B he hi
  refine Words.models_pair ha h.gen B L ?_ ?_ ?_ ?_
  · exact ⟨W B D 1 0,by rw [hl _ _ (by decide),pow_one,pow_zero,mul_one]⟩
  · exact ⟨W B D 0 1,by rw [hl _ _ (by decide),pow_zero,pow_one,one_mul]⟩
  · intro i
    apply by_words B he hD (U := ((maximal A).restrictScalars ℂ).comap L) _ (B i)
    intro p q hp
    change L (W B D p q) ∈ maximal A
    rw [hl p q hp]
    apply Ideal.pow_le_self hp.ne'
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.gen.left _) (Ideal.pow_mem_pow h.gen.right _)
  intro i j
  have hm (v : Vec (radicalDim H)) (hh : ∀ p q, 0 < p+q →
      L (law B D v (W B D p q)) = L v*L (W B D p q)) (u) :
      L (law B D v u) = L v*L u :=
    word_ext B he hD (L.comp (law B D v)) (((LinearMap.mul ℂ _) (L v)).comp L) hh u
  apply hm
  intro p q hp
  rw [comm,mul_comm]
  apply hm
  intro k l hk
  rw [mul B D he hp hk,hl _ _ (by omega),hl _ _ hp,hl _ _ hk,pow_add,pow_add]
  ring

end FiniteHilbert.Seven
