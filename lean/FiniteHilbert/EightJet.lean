import FiniteHilbert.EightTable

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m p q i j : ℕ} (B : Frame e m) (D : Coeff)

def C (p q : ℕ) : Dual ℂ (Vec m) :=
  B.constr ℂ fun a ↦ if xp a = p ∧ yp a = q then (1 : ℂ) else 0

theorem C_basis (p q : ℕ) (a : Key e) :
    C B p q (B a) = if xp a = p ∧ yp a = q then 1 else 0 :=
  Basis.constr_basis _ _ _ _

theorem C_zero (x : Vec m) : C B 0 0 x = 0 := by
  have hh : C B 0 0 = 0 := by
    apply B.ext
    intro a
    have h := (bounds a).1
    unfold size at h
    rw [C_basis,if_neg (by omega)]
    rfl
  rw [hh,LinearMap.zero_apply]

def Below (e i j : ℕ) := 0 < i+j ∧ i+j ≤ e ∧ j < 3

theorem C_M (h : Below e i j) (p q : ℕ) :
    C B i j (M B p q) = if p = i ∧ q = j then 1 else 0 := by
  unfold M
  split
  · rename_i h
    rw [C_basis,(index_ok h).1,(index_ok h).2]
  rename_i h'
  rw [map_zero,if_neg (by rintro ⟨rfl,rfl⟩;exact h' h)]

theorem C_low (h : Below e i j) (hq : q < 3) :
    C B i j (W B D p q) = if p = i ∧ q = j then 1 else 0 := by
  rw [low B D hq,C_M B h]

def Marked (D : Coeff) := D.q = 0 ∧ D.r = 0
def Flat (D : Coeff) := Marked D ∧ D.a = 0
def PureCube (D : Coeff) :=
  Flat D ∧ D.p = 0 ∧ D.b = 0 ∧ D.k = 0 ∧ D.c = 0 ∧ D.d = 0 ∧ D.j = 0
def Strip (i j : ℕ) :=
  i+j ≤ 3 ∨ Flat D ∧ i+2*j ≤ 5 ∨ PureCube D

theorem C_large (h : Below e i j) (hs : Strip D i j) (hl : 4 ≤ p+q) (hq : 3 ≤ q) :
    C B i j (W B D p q) = 0 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [high]
    have hh {u v : ℕ} (hv : v < q+3) (hu : 4 ≤ u+v)
        (ht : i+j < u+v ∨ i+2*j < u+2*v) : C B i j (W B D u v) = 0 := by
      by_cases hz : 3 ≤ v
      · exact ih v hv hu hz
      rw [C_low B D h (by omega),if_neg (by omega)]
    rcases hs with hs|⟨⟨⟨hQ,hR⟩,hA⟩,hs⟩|⟨⟨⟨hQ,hR⟩,hA⟩,hP,hB,hK,hC,hD,hJ⟩
    · simp (disch := omega) only [map_add,map_smul,hh,smul_zero,add_zero]
    · simp (disch := omega) only [hQ,hR,hA,zero_smul,map_add,map_smul,map_zero,hh,
        smul_zero,add_zero]
    simp [hQ,hR,hA,hP,hB,hK,hC,hD,hJ]

theorem C_y3 (h : Below e i j) : C B i j (W B D 0 3) = D.get i j := by
  rw [show 3=0+3 by decide,high]
  simp (disch := decide) only [map_add,map_smul,C_low B D h,smul_eq_mul]
  change 0 < i+j ∧ i+j ≤ e ∧ j < 3 at h
  have hj := h.2.2
  interval_cases j <;> match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp [Coeff.get]

theorem C_W (h : Below e i j) (hs : Strip D i j) (p q : ℕ) :
    C B i j (W B D p q) =
      (if p=i ∧ q=j then 1 else 0) + (if p=0 ∧ q=3 then D.get i j else 0) := by
  by_cases hq : q < 3
  · rw [C_low B D h hq,if_neg (by omega : ¬(p=0 ∧ q=3)),add_zero]
  rw [if_neg (by have := h.2.2;omega : ¬(p=i ∧ q=j)),zero_add]
  split
  · rename_i hv
    obtain ⟨rfl,rfl⟩ := hv
    exact C_y3 B D h
  exact C_large B D h hs (by omega) (by omega)

def star (i j : ℕ) (x y : Vec m) : ℂ :=
  ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1), C B k l x * C B (i-k) (j-l) y

theorem star_basis (i j : ℕ) (a b : Key e) : star B i j (B a) (B b) =
    if xp a+xp b=i ∧ yp a+yp b=j then 1 else 0 := by
  simp only [star,C_basis,ite_mul,zero_mul,one_mul,ite_and,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_range]
  split_ifs <;> first | rfl | omega

theorem correction (i j : ℕ) (a b : Key e) :
    (if xp a+xp b=0 ∧ yp a+yp b=3 then D.get i j else 0) =
    (C B 0 1 (B a)*C B 0 2 (B b)+C B 0 2 (B a)*C B 0 1 (B b))*D.get i j := by
  have ha := bounds a
  have hb := bounds b
  rw [C_basis,C_basis,C_basis,C_basis]
  split_ifs <;> first | omega | simp

theorem C_mul (h : Below e i j) (hs : Strip D i j) (x y : Vec m) :
    C B i j (law B D x y) = star B i j x y +
      (C B 0 1 x*C B 0 2 y+C B 0 2 x*C B 0 1 y)*D.get i j := by
  let f : Vec m →ₗ[ℂ] Vec m →ₗ[ℂ] ℂ :=
    (∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
      (C B k l).smulRight (C B (i-k) (j-l))) +
    D.get i j • ((C B 0 1).smulRight (C B 0 2)+(C B 0 2).smulRight (C B 0 1))
  have hf (u v) : f u v = star B i j u v +
      (C B 0 1 u*C B 0 2 v+C B 0 2 u*C B 0 1 v)*D.get i j := by
    simp only [f,star,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_eq_mul,mul_comm (D.get i j)]
  have he : (law B D).compr₂ (C B i j) = f := by
    apply B.ext
    intro a
    apply B.ext
    intro b
    rw [LinearMap.compr₂_apply,on_basis,C_W B D h hs,hf,star_basis,correction]
  rw [← hf,← he,LinearMap.compr₂_apply]

end FiniteHilbert.Eight
