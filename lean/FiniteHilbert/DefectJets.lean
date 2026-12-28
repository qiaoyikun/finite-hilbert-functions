import FiniteHilbert.DefectNormal

/-!
# Recovering a relation from products

Read the degree-one, two and three components of the word basis at a
tangent vector. The absence of x² in the basis contributes the two
correction terms −q and f. These formulas apply to arbitrary lifts
of the three generators.
-/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

abbrev V := ℂ × ℂ × ℂ
abbrev R := Vec (radicalDim H)

def quad (C : Coeff) (w : V) := w.1^2 + C.i*w.2.1^2 + C.j*w.2.2^2
def cubic (C : Coeff) (w : V) := C.a*w.2.1^3 + 3*C.c*w.2.1*w.2.2^2 + C.d*w.2.2^3
def X : V := (1,0,0)
def Y : V := (0,1,0)
def Z : V := (0,0,1)

def mon (w : V) (p q r : ℕ) := w.1^p*w.2.1^q*w.2.2^r

variable (B : Frame) (C : Coeff) (w : V) {n p q r : ℕ}

def jet (n : ℕ) := B.constr ℂ fun i ↦ if size i = n then mon w (xp i) (yp i) (zp i) else 0

theorem jet_basis (n : ℕ) (i : Key) :
    jet B w n (B i) = if size i = n then mon w (xp i) (yp i) (zp i) else 0 :=
  Basis.constr_basis _ _ _ _

theorem jet_M (hn : n ≤ 3) (hl : 0 < p+q+r) (hx : p ≤ 1) :
    jet B w n (M B p q r) = if p+q+r = n then mon w p q r else 0 := by
  by_cases hu : p+q+r ≤ 3
  · obtain ⟨h1,h2,h3⟩ := tag_ok (by omega : p < 2) hl hu
    rw [M,if_pos hu,jet_basis,size,h1,h2,h3]
  rw [M_stop B (by omega),map_zero,if_neg (by omega)]

set_option maxHeartbeats 500000 in
theorem jet_W (hn : 1 ≤ n) (hn' : n ≤ 3) (hl : 2 ≤ p+q+r) (hx : p ≤ 2)
    (hq : n = 3 → quad C w = 0) :
    jet B w n (W B C p q r) =
      (if p+q+r = n then mon w p q r else 0) +
      if p = 2 ∧ q+r = 0 then
        (if n = 1 then 0 else if n = 2 then -quad C w else cubic C w) else 0 := by
  by_cases hp : p < 2
  · rw [W,if_pos hp,jet_M B w hn' (by omega) (by omega),if_neg (by omega : ¬(p=2 ∧ q+r=0)),
      add_zero]
  obtain rfl : p = 2 := by omega
  by_cases hu : 3 < 2+q+r
  · rw [W_stop B C hu,map_zero,if_neg (by omega),if_neg (by omega : ¬(2=2 ∧ q+r=0)),add_zero]
  rw [W,if_neg hp]
  simp only [map_add,map_smul,smul_eq_mul]
  rw [jet_M B w hn' (by omega) (by decide),jet_M B w hn' (by omega) (by decide),
    jet_M B w hn' (by omega) (by decide),jet_M B w hn' (by omega) (by decide),
    jet_M B w hn' (by omega) (by decide)]
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl|rfl|rfl
  · rcases (by omega : (q=0 ∧ r=0) ∨ (q=1 ∧ r=0) ∨ (q=0 ∧ r=1)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  · rcases (by omega : (q=0 ∧ r=0) ∨ (q=1 ∧ r=0) ∨ (q=0 ∧ r=1)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [mon,quad]
    ring
  have h := hq rfl
  unfold quad at h
  rcases (by omega : (q=0 ∧ r=0) ∨ (q=1 ∧ r=0) ∨ (q=0 ∧ r=1)) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [mon,cubic]
  · ring
  · linear_combination -w.2.1*h
  linear_combination -w.2.2*h

theorem jet_X (i : Key) :
    jet B X 1 (B i) = if xp i = 1 ∧ size i = 1 then 1 else 0 := by
  rw [jet_basis]
  cases i <;> simp [X,mon,xp,yp,zp,size]

theorem correction (i j : Key) (d : ℂ) :
    (if xp i+xp j = 2 ∧ (yp i+yp j)+(zp i+zp j) = 0 then d else 0) =
      jet B X 1 (B i)*jet B X 1 (B j)*d := by
  have hi := (bounds i).1
  have hj := (bounds j).1
  rw [jet_X,jet_X]
  unfold size
  split_ifs <;> first | omega | simp

theorem mono_mul (i j : Key) :
    mon w (xp i+xp j) (yp i+yp j) (zp i+zp j) =
      mon w (xp i) (yp i) (zp i)*mon w (xp j) (yp j) (zp j) := by
  simp only [mon,pow_add]
  ring

theorem jet_pair (i j : Key) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hq : n = 3 → quad C w = 0) :
    jet B w n (law B C (B i) (B j)) =
      (if size i+size j = n then mon w (xp i) (yp i) (zp i)*mon w (xp j) (yp j) (zp j) else 0) +
      jet B X 1 (B i)*jet B X 1 (B j)*
      (if n = 1 then 0 else if n = 2 then -quad C w else cubic C w) := by
  have hi := bounds i
  have hj := bounds j
  unfold size at hi hj
  rw [law_basis,jet_W B C w hn hn' (by omega) (by omega) hq,correction,mono_mul]
  rw [show xp i+xp j+(yp i+yp j)+(zp i+zp j) = size i+size j by unfold size;omega]

theorem jet_one (u v : R) : jet B w 1 (law B C u v) = 0 := by
  have h : (law B C).compr₂ (jet B w 1) = 0 := by
    apply B.ext;intro i;apply B.ext;intro j
    have hi := (bounds i).2.1
    have hj := (bounds j).2.1
    change jet B w 1 (law B C (B i) (B j)) = 0
    rw [jet_pair B C w i j le_rfl (by decide) (by simp),if_neg (by omega)]
    simp
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

theorem jet_two (u v : R) :
    jet B w 2 (law B C u v) =
      jet B w 1 u*jet B w 1 v - jet B X 1 u*jet B X 1 v*quad C w := by
  let f := jet B w 1
  let l := jet B X 1
  have h : (law B C).compr₂ (jet B w 2) = f.smulRight f - quad C w • l.smulRight l := by
    apply B.ext;intro i;apply B.ext;intro j
    have hi := (bounds i).2.1
    have hj := (bounds j).2.1
    simp only [LinearMap.compr₂_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_eq_mul,f,l]
    rw [jet_pair B C w i j (by decide) (by decide) (by simp),
      jet_basis B w,jet_basis B w]
    norm_num
    split_ifs <;> first | omega | ring
  have hh := DFunLike.congr_fun (DFunLike.congr_fun h u) v
  simp only [LinearMap.compr₂_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_eq_mul,f,l] at hh
  rw [hh,mul_comm (quad C w)]

theorem jet_three (hq : quad C w = 0) (u v : R) :
    jet B w 3 (law B C u v) = jet B w 1 u*jet B w 2 v + jet B w 2 u*jet B w 1 v +
      jet B X 1 u*jet B X 1 v*cubic C w := by
  let f := jet B w 1
  let r := jet B w 2
  let l := jet B X 1
  have h : (law B C).compr₂ (jet B w 3) =
      f.smulRight r + r.smulRight f + cubic C w • l.smulRight l := by
    apply B.ext;intro i;apply B.ext;intro j
    have hi := (bounds i).2.1
    have hj := (bounds j).2.1
    simp only [LinearMap.compr₂_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_eq_mul,f,l,r]
    rw [jet_pair B C w i j (by decide) le_rfl (fun _ ↦ hq),
      jet_basis B w,jet_basis B w,jet_basis B w,jet_basis B w]
    norm_num
    rw [mul_comm (cubic C w)]
    congr 1
    split_ifs <;> first | omega | ring
  have hh := DFunLike.congr_fun (DFunLike.congr_fun h u) v
  simp only [LinearMap.compr₂_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_eq_mul,f,l,r] at hh
  rw [hh,mul_comm (cubic C w)]

theorem jet_triple (hq : quad C w = 0) (u v r : R) :
    jet B w 3 (law B C (law B C u v) r) = jet B w 1 u * jet B w 1 v * jet B w 1 r := by
  rw [jet_three B C w hq,jet_one,jet_two,jet_one,hq]
  ring

end FiniteHilbert.Eleven
