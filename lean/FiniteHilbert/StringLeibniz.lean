import FiniteHilbert.StringSubspaces
import FiniteHilbert.DerivationDimension

/-!
# Differentiating two strings

Choose the images of the two generators. The Leibniz rule along each
string determines the linear extension. Three equations remain, one for
the end of each string and one for the square of the second generator.
The end of the mixed string may be a nonzero multiple of a pure power.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.TwoStrings
open OrbitParam

abbrev Images (d : ℕ) := Vec d × Vec d

variable {e b d : ℕ} (B : Frame e b d) (L : Rule)

/-- Recursive differentiation of the string starting at the given generator. -/
def rate (w : ℕ → Vec d) (start : Images d →ₗ[ℂ] Vec d) : ℕ → Images d →ₗ[ℂ] Vec d
  | 0 => start
  | i+1 => (law B L (w i)).comp (LinearMap.fst ..) +
      (law B L (P B 0)).comp (rate w start i)

def DP := rate B L (P B) (LinearMap.fst ..)
def DY := rate B L (Y B L) (LinearMap.snd ..)

theorem DP_zero (u : Images d) : DP B L 0 u = u.1 := rfl
theorem DY_zero (u : Images d) : DY B L 0 u = u.2 := rfl

theorem DP_succ (u : Images d) (i : ℕ) :
    DP B L (i+1) u = law B L (P B i) u.1 + law B L (P B 0) (DP B L i u) := by
  rw [DP,rate]; rfl

theorem DY_succ (u : Images d) (i : ℕ) :
    DY B L (i+1) u = law B L (Y B L i) u.1 + law B L (P B 0) (DY B L i u) := by
  rw [DY,rate]; rfl

def extend : Images d →ₗ[ℂ] Endom d :=
  (B.constr ℂ (Sum.elim (fun i ↦ DP B L i.val) (fun i ↦ DY B L i.val))).flip

theorem extend_P (u : Images d) {i : ℕ} (hi : i < e) :
    extend B L u (P B i) = DP B L i u := by
  rw [extend,LinearMap.flip_apply,P,dif_pos hi,B.constr_basis]; rfl

theorem extend_Y (u : Images d) {i : ℕ} (hi : i < b) :
    extend B L u (Y B L i) = DY B L i u := by
  rw [extend,LinearMap.flip_apply,Y,dif_pos hi,B.constr_basis]; rfl

def evaluate : Endom d →ₗ[ℂ] Images d :=
  ((LinearMap.id : Endom d →ₗ[ℂ] Endom d).flip (P B 0)).prod
    ((LinearMap.id : Endom d →ₗ[ℂ] Endom d).flip (Y B L 0))

theorem evaluate_extend (he : 0 < e) (hb : 0 < b) (u : Images d) :
    evaluate B L (extend B L u) = u := by
  change (extend B L u (P B 0),extend B L u (Y B L 0)) = u
  rw [extend_P B L u he,extend_Y B L u hb,DP_zero,DY_zero]

def squareError : Images d →ₗ[ℂ] Vec d :=
  (((leibniz (law B L)).comp (extend B L)).flip (Y B L 0)).flip (Y B L 0)

def mixedError : Images d →ₗ[ℂ] Vec d := DY B L b - (extend B L).flip (Y B L b)

def equations : Images d →ₗ[ℂ] Vec d × Vec d × Vec d :=
  (squareError B L).prod ((DP B L e).prod (mixedError B L))

theorem equations_iff (u : Images d) :
    u ∈ LinearMap.ker (equations B L) ↔
      squareError B L u = 0 ∧ DP B L e u = 0 ∧ DY B L b u = extend B L u (Y B L b) := by
  rw [LinearMap.mem_ker]
  change (_,_,DY B L b u - extend B L u (Y B L b)) = ((0,0,0) : Vec d × Vec d × Vec d) ↔ _
  simp only [Prod.mk.injEq,sub_eq_zero]

variable {L} {D : Endom d}

theorem DP_evaluate (hd : D ∈ lawDerivations (law B L)) (i : ℕ) :
    DP B L i (evaluate B L D) = D (P B i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [DP_succ,ih,show P B (i+1) = law B L (P B 0) (P B i) by rw [pp,zero_add],
      (mem_lawDerivations _ _).mp hd,comm B L (D _)]
    rfl

theorem DY_evaluate (h : Valid e b L) (hd : D ∈ lawDerivations (law B L)) (i : ℕ) :
    DY B L i (evaluate B L D) = D (Y B L i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [DY_succ,ih,show Y B L (i+1) = law B L (P B 0) (Y B L i) by rw [py B L h,zero_add],
      (mem_lawDerivations _ _).mp hd,comm B L (D _)]
    rfl

theorem extend_evaluate (h : Valid e b L) (hd : D ∈ lawDerivations (law B L)) :
    extend B L (evaluate B L D) = D := by
  apply B.ext
  rintro (i|i)
  · rw [← P_fin B,extend_P _ _ _ i.isLt,DP_evaluate B hd]
  · rw [← Y_fin B L,extend_Y _ _ _ i.isLt,DY_evaluate B h hd]

theorem equations_of (h : Valid e b L) (hd : D ∈ lawDerivations (law B L)) :
    evaluate B L D ∈ LinearMap.ker (equations B L) := by
  rw [equations_iff,DP_evaluate B hd,DY_evaluate B h hd,extend_evaluate B h hd,
    P_zero B le_rfl,map_zero]
  refine ⟨?_,rfl,rfl⟩
  change leibniz (law B L) (extend B L (evaluate B L D)) _ _ = 0
  rw [extend_evaluate B h hd,LinearMap.mem_ker.mp hd]
  rfl

private theorem swap {v w : Vec d} (hd : leibniz (law B L) D v w = 0) :
    leibniz (law B L) D w v = 0 := by
  rw [leibniz_apply,sub_sub] at hd ⊢
  rwa [comm B L w v,comm B L (D w),comm B L w (D v),add_comm]

private theorem step (h : Valid e b L) {x v w : Vec d}
    (hx : leibniz (law B L) D x = 0) (hd : leibniz (law B L) D v w = 0) :
    leibniz (law B L) D (law B L x v) w = 0 := by
  have eq (u : Vec d) : D (law B L x u) = law B L (D x) u + law B L x (D u) := by
    rw [← sub_eq_zero,← sub_sub,← leibniz_apply,hx]; rfl
  rw [leibniz_apply,sub_sub,sub_eq_zero] at hd
  rw [leibniz_apply,assoc B L h,eq,hd,eq,map_add,map_add,LinearMap.add_apply,
    assoc B L h,assoc B L h,assoc B L h]
  abel

/-- In a two-string algebra the Leibniz rule at x against every vector,
together with the rule for y², suffices. -/
theorem generators_test (h : Valid e b L)
    (hx : leibniz (law B L) D (P B 0) = 0)
    (hy : leibniz (law B L) D (Y B L 0) (Y B L 0) = 0) :
    D ∈ lawDerivations (law B L) := by
  have hp (i : ℕ) (w : Vec d) : leibniz (law B L) D (P B i) w = 0 := by
    induction i with
    | zero => rw [hx]; rfl
    | succ i ih =>
      rw [show P B (i+1) = law B L (P B 0) (P B i) by rw [pp,zero_add]]
      exact step B h hx ih
  have hm (w : Vec d) (hw : leibniz (law B L) D (Y B L 0) w = 0) (i : ℕ) :
      leibniz (law B L) D (Y B L i) w = 0 := by
    induction i with
    | zero => exact hw
    | succ i ih =>
      rw [show Y B L (i+1) = law B L (P B 0) (Y B L i) by rw [py B L h,zero_add]]
      exact step B h hx ih
  have hz : leibniz (law B L) D (Y B L 0) = 0 := by
    apply B.ext
    rintro (i|i)
    · rw [← P_fin B]; exact swap B (hp _ _)
    · rw [← Y_fin B L]; exact swap B (hm _ hy _)
  rw [LinearMap.mem_ker]
  apply B.ext
  rintro (i|i)
  · rw [← P_fin B]; exact LinearMap.ext (hp _)
  · rw [← Y_fin B L]
    exact LinearMap.ext fun w ↦ hm w (by rw [hz]; rfl) _

theorem derivation_of (h : Valid e b L) (he : 0 < e) {u : Images d}
    (hu : u ∈ LinearMap.ker (equations B L)) :
    extend B L u ∈ lawDerivations (law B L) := by
  obtain ⟨hy,hp,hm⟩ := (equations_iff B L u).mp hu
  have ep (i : ℕ) (hi : i ≤ e) : extend B L u (P B i) = DP B L i u := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [P_zero B le_rfl,map_zero,hp]
    · exact extend_P B L u hi
  have em (i : ℕ) (hi : i ≤ b) : extend B L u (Y B L i) = DY B L i u := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hm.symm
    · exact extend_Y B L u hi
  refine generators_test B h ?_ hy
  apply B.ext
  rintro (i|i)
  · rw [← P_fin B,leibniz_apply,pp,zero_add,ep _ i.isLt,DP_succ,ep _ he.le,DP_zero,
      ep _ i.isLt.le,comm B L u.1,add_sub_cancel_left,sub_self]
    rfl
  · rw [← Y_fin B L,leibniz_apply,py B L h,zero_add,em _ i.isLt,DY_succ,ep _ he.le,DP_zero,
      em _ i.isLt.le,comm B L u.1,add_sub_cancel_left,sub_self]
    rfl

def derivationEquiv (h : Valid e b L) (he : 0 < e) (hb : 0 < b) :
    lawDerivations (law B L) ≃ₗ[ℂ] LinearMap.ker (equations B L) :=
  LinearEquiv.ofLinear
    (((evaluate B L).domRestrict _).codRestrict _ fun D ↦ equations_of B h D.property)
    (((extend B L).domRestrict _).codRestrict _ fun u ↦ derivation_of B h he u.property)
    (LinearMap.ext fun u ↦ Subtype.ext (evaluate_extend B L he hb u.val))
    (LinearMap.ext fun D ↦ Subtype.ext (extend_evaluate B h D.property))

theorem equation_rank (h : Valid e b L) (he : 0 < e) (hb : 0 < b) :
    finrank ℂ (LinearMap.range (equations B L)) + derivationDim (law B L) = 2*d := by
  rw [derivationDim,(derivationEquiv B h he hb).finrank_eq,
    LinearMap.finrank_range_add_finrank_ker]
  simp [Images,Vec,two_mul]

end FiniteHilbert.TwoStrings
