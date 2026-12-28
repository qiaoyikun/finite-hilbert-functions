import FiniteHilbert.WordBasis
import FiniteHilbert.RestrictedProducts
import HilbertModality.EightFinite

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

/- We use a monic cubic in y. The subscript on a coefficient in the
calculation below is the pair (x-exponent,y-exponent). -/
structure Coeff where
  p : ℂ
  q : ℂ
  r : ℂ
  a : ℂ
  b : ℂ
  k : ℂ
  c : ℂ
  d : ℂ
  j : ℂ

def Coeff.get (D : Coeff) (i j : ℕ) : ℂ :=
  match i,j with
  | 1,2 => D.p
  | 2,1 => D.q
  | 3,0 => D.r
  | 4,0 => D.a
  | 3,1 => D.b
  | 2,2 => D.k
  | 5,0 => D.c
  | 4,1 => D.d
  | 3,2 => D.j
  | _,_ => 0

abbrev Key (e : ℕ) := Fin e ⊕ Fin e ⊕ Fin (e-1)
abbrev Frame (e m : ℕ) := Basis (Key e) ℂ (Vec m)

variable {e m p q i j t : ℕ} (B : Frame e m) (D : Coeff)

def xp : Key e → ℕ
  | .inl i => i.val+1
  | .inr (.inl i) => i.val
  | .inr (.inr i) => i.val

def yp : Key e → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

abbrev size (i : Key e) := xp i + yp i
def wt (i : Key e) := size i - 1

theorem bounds (i : Key e) : 0 < size i ∧ size i ≤ e ∧ yp i < 3 := by
  rcases i with i|i|i <;> simp only [size,xp,yp] <;> omega

def index (h : 0 < p+q ∧ p+q ≤ e ∧ q < 3) : Key e :=
  if h0 : q = 0 then .inl ⟨p-1,by omega⟩ else
  if h1 : q = 1 then .inr (.inl ⟨p,by omega⟩) else .inr (.inr ⟨p,by omega⟩)

theorem index_ok (h : 0 < p+q ∧ p+q ≤ e ∧ q < 3) :
    xp (index h) = p ∧ yp (index h) = q := by
  rcases (by omega : q=0 ∨ q=1 ∨ q=2) with rfl|rfl|rfl <;> simp [index,xp,yp]
  omega

theorem index_eq (a : Key e) : index (bounds a) = a := by
  rcases a with i|i|i <;> simp [index,xp,yp]

def M (p q : ℕ) := if h : 0 < p+q ∧ p+q ≤ e ∧ q < 3 then B (index h) else 0

def W (p : ℕ) : ℕ → Vec m
  | 0 => M B p 0
  | 1 => M B p 1
  | 2 => M B p 2
  | q+3 =>
    D.p • W (p+1) (q+2) + D.q • W (p+2) (q+1) + D.r • W (p+3) q +
    D.a • W (p+4) q + D.b • W (p+3) (q+1) + D.k • W (p+2) (q+2) +
    D.c • W (p+5) q + D.d • W (p+4) (q+1) + D.j • W (p+3) (q+2)
termination_by q => q

theorem low (h : q < 3) : W B D p q = M B p q := by
  rcases (by omega : q=0 ∨ q=1 ∨ q=2) with rfl|rfl|rfl <;> rw [W]

theorem high (p q : ℕ) : W B D p (q+3) =
    D.p • W B D (p+1) (q+2) + D.q • W B D (p+2) (q+1) + D.r • W B D (p+3) q +
    D.a • W B D (p+4) q + D.b • W B D (p+3) (q+1) + D.k • W B D (p+2) (q+2) +
    D.c • W B D (p+5) q + D.d • W B D (p+4) (q+1) + D.j • W B D (p+3) (q+2) := by rw [W]

theorem word (a : Key e) : W B D (xp a) (yp a) = B a := by
  rw [low B D (bounds a).2.2,M,dif_pos (bounds a),index_eq]

theorem stop (h : e < p+q) : W B D p q = 0 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hl : q < 3
    · rw [low B D hl,M,dif_neg (by omega)]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
    rw [high]
    simp (disch := omega) only [ih,smul_zero,add_zero]

def law := Words.table B fun i j ↦ W B D (xp i + xp j) (yp i + yp j)

theorem on_basis (a b : Key e) : law B D (B a) (B b) =
    W B D (xp a+xp b) (yp a+yp b) := by simp [law]

theorem comm (x y) : law B D x y = law B D y x := by
  apply Words.comm B _ x y
  intro a b
  rw [on_basis,on_basis,Nat.add_comm (xp a),Nat.add_comm (yp a)]

theorem shift (f : EndVec m)
    (h : ∀ a, f (B a) = W B D (i+xp a) (j+yp a)) (hp : 0 < p+q) :
    f (W B D p q) = W B D (i+p) (j+q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hu : e < p+q
    · rw [stop B D hu,stop B D (by omega),map_zero]
    by_cases hl : q < 3
    · have hb : 0 < p+q ∧ p+q ≤ e ∧ q < 3 := ⟨hp,by omega,hl⟩
      rw [low B D hl,M,dif_pos hb,h,(index_ok hb).1,(index_ok hb).2]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
    rw [high,← Nat.add_assoc j q,high]
    simp (disch := omega) only [map_add,map_smul,ih,Nat.add_assoc]

theorem mul_basis (hp : 0 < p+q) (a) :
    law B D (B a) (W B D p q) = W B D (xp a+p) (yp a+q) :=
  shift B D _ (on_basis B D a) hp

theorem mul (hi : 0 < i+j) (hp : 0 < p+q) :
    law B D (W B D i j) (W B D p q) = W B D (i+p) (j+q) := by
  apply shift B D _ _ hp
  intro a
  rw [comm,mul_basis B D hi,Nat.add_comm (xp a),Nat.add_comm (yp a)]

theorem assoc (x y z) : law B D (law B D x y) z = law B D x (law B D y z) := by
  apply Words.assoc B _ x y z
  intro a b c
  have ha := (bounds a).1
  have hb := (bounds b).1
  have hc := (bounds c).1
  unfold size at ha hb hc
  rw [← word B D a,← word B D b,← word B D c,mul B D ha hb,
    mul B D hb hc,mul B D (by omega) hc,mul B D ha (by omega),Nat.add_assoc,Nat.add_assoc (yp a)]

theorem reach (h : t < p+q) : W B D p q ∈ powerFromOne (law B D) t := by
  induction t generalizing p q with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    rcases p with _|p
    · rcases q with _|q
      · omega
      have hh := law_mul_mem (W B D 0 1) (ih (by omega : t < 0+q))
      rw [mul B D (by omega) (by omega),Nat.add_comm 1 q] at hh
      exact hh
    have hh := law_mul_mem (W B D 1 0) (ih (by omega : t < p+q))
    rw [mul B D (by omega) (by omega),Nat.add_comm 1 p,Nat.zero_add] at hh
    exact hh

theorem W_mem (h : t < p+q) : W B D p q ∈ Words.layer B wt t := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hu : e < p+q
    · rw [stop B D hu]
      exact Submodule.zero_mem _
    by_cases hl : q < 3
    · have hb : 0 < p+q ∧ p+q ≤ e ∧ q < 3 := ⟨by omega,by omega,hl⟩
      rw [low B D hl,M,dif_pos hb]
      exact Words.word_mem _ _ _ (by unfold wt size;rw [(index_ok hb).1,(index_ok hb).2];omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
    rw [high]
    repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | exact ih _ (by omega) (by omega)

theorem powers (t) : powerFromOne (law B D) t = Words.layer B wt t := by
  apply Words.powers
  · intro a b
    rw [on_basis]
    have ha := (bounds a).1
    have hb := (bounds b).1
    unfold size at ha hb
    exact W_mem B D (by unfold wt size;omega)
  intro a t h
  have ha := (bounds a).1
  unfold wt size at h
  unfold size at ha
  rw [← word B D a]
  exact reach B D (by omega)

abbrev F := Binary.Eight.F
abbrev FrameAt (s : ℕ) := Frame (s+3) (radicalDim (F s))

theorem basis (s : ℕ) : Nonempty (FrameAt s) := by
  have hc : Fintype.card (Fin (radicalDim (F s))) = Fintype.card (Key (s+3)) := by
    simp [Key,radicalDim,F,Binary.Eight.F,block,List.sum_replicate]
    omega
  exact ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq hc)⟩

theorem degree (s) : lastDegree (F s) = s+3 := by simp [lastDegree,F,Binary.Eight.F,block]

set_option maxRecDepth 2048 in
private theorem ranks (s : ℕ) (hs : s ≤ 2) :
    ∀ t : Fin (s+4), Fintype.card {i : Key (s+3) // t.val ≤ wt i} =
      ((F s).drop (t.val+1)).sum := by
  rcases (by omega : s=0 ∨ s=1 ∨ s=2) with rfl|rfl|rfl <;> decide

theorem mem {s : ℕ} (B : FrameAt s) (hs : s ≤ 2) (D : Coeff) : law B D ∈ X (F s) := by
  refine ⟨?_,comm _ _,assoc _ _,?_,?_⟩
  · rcases (by omega : s=0 ∨ s=1 ∨ s=2) with rfl|rfl|rfl <;> decide
  · rw [degree,powers,Words.layer]
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have h := (bounds i).2.1
    change s+3 ≤ size i - 1 at hi
    omega
  intro t ht
  rw [degree] at ht
  rw [powers,Words.layer_rank,Nat.card_eq_fintype_card]
  exact ranks s hs ⟨t,by omega⟩

end FiniteHilbert.Eight
