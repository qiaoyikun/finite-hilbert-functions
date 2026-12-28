import FiniteHilbert.EightRelation
import FiniteHilbert.Rectangular
import FiniteHilbert.PolynomialTests

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

/- We move the cubic equation together with all words of degrees one
through five. The low coefficients necessarily vanish at a generating pair. -/

variable {e m : ℕ} (B : Frame e m) (D : Coeff)

def pack (D : Coeff) : Vec 15 :=
  ![D.p,D.q,D.r,D.a,D.b,D.k,D.c,D.d,D.j,1,0,0,0,0,0]

def unpack (w : Vec 15) : Coeff := ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8⟩

def small (β : Law m) (u v : Vec m) (w : Vec 15) : Vec m :=
  w 10 • u + w 11 • v + w 12 • β u u + w 13 • β u v + w 14 • β v v

def cols (β : Law m) (u v : Vec m) : Vec 15 →ₗ[ℂ] Vec m where
  toFun w := rhs (unpack w) β u v - w 9 • β v (β v v) + small β u v w
  map_add' x y := by
    simp only [rhs,unpack,small,Pi.add_apply,add_smul]
    abel
  map_smul' r x := by
    simp only [rhs,unpack,small,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,
      smul_sub,smul_smul]

theorem cols_apply (β : Law m) (u v : Vec m) (w : Vec 15) :
    cols β u v w = rhs (unpack w) β u v - w 9 • β v (β v v) + small β u v w := rfl

theorem cols_zero :
    pack D ∈ LinearMap.ker (cols (law B D) (M B 1 0) (M B 0 1)) := by
  rw [LinearMap.mem_ker,cols_apply,show unpack (pack D) = D from rfl,← monic B D]
  change _ - (1 : ℂ) • _ + ((0:ℂ) • _ + (0:ℂ) • _ + (0:ℂ) • _ + (0:ℂ) • _ + (0:ℂ) • _) = _
  simp

theorem map_cols {β γ : Law m} {T : Vec m ≃ₗ[ℂ] Vec m}
    (h : ∀ x y, T (β x y) = γ (T x) (T y)) (u v : Vec m) (w : Vec 15) :
    T (cols β u v w) = cols γ (T u) (T v) w := by
  simp only [cols_apply,rhs,small,map_sub,map_smul,map_add,h]

def tag : ℕ → ℕ → Fin 15
  | 1,2 => 0
  | 2,1 => 1
  | 3,0 => 2
  | 4,0 => 3
  | 3,1 => 4
  | 2,2 => 5
  | 5,0 => 6
  | 4,1 => 7
  | 3,2 => 8
  | 1,0 => 10
  | 0,1 => 11
  | 2,0 => 12
  | 1,1 => 13
  | _,_ => 14

set_option maxHeartbeats 900000 in
theorem cols_tag {p q : ℕ} (hp : 0 < p+q) (hu : p+q ≤ 5) (hq : q < 3) :
    cols (law B D) (M B 1 0) (M B 0 1) (Pi.single (tag p q) 1) = W B D p q := by
  rw [cols_apply,← low B D (by decide : 0 < 3),← low B D (by decide : 1 < 3)]
  simp (disch := decide) only [rhs,small,mul,unpack]
  have hp' : p ≤ 5 := by omega
  rcases (by omega : q=0 ∨ q=1 ∨ q=2) with rfl|rfl|rfl <;> interval_cases p <;>
    first | omega | simp +decide [tag,Pi.single_apply]

theorem cols_surj (he : e ≤ 5) :
    Function.Surjective (cols (law B D) (M B 1 0) (M B 0 1)) := by
  rw [← LinearMap.range_eq_top,eq_top_iff,← B.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨hl,hu,hq⟩ := bounds i
  exact ⟨_,(cols_tag B D hl (hu.trans he) hq).trans (word B D i)⟩

end FiniteHilbert.Eight
