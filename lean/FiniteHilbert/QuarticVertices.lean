import FiniteHilbert.QuarticChart

/-!
# The proposed vertices of the infinite quartic diagram

The parameter is B³/A² on tuples (A,B,0,1,0). The exceptional
parameter will have one extra immediate specialization.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

inductive Vertex
  | pure
  | triple
  | double
  | regular (t : Option ℂ)

def special : ℂ := -27/64

theorem special_ne : special ≠ 0 := by norm_num [special]

def normal (a b : ℂ) : Q := ⟨a,b,0,1,0⟩

def Q.regular : Option ℂ → Q
  | none => normal 0 1
  | some t => if t = 0 then normal 1 0 else normal t t

def Vertex.form : Vertex → Q
  | .pure => ⟨1,0,0,0,0⟩
  | .triple => normal 0 0
  | .double => ⟨0,0,1,0,0⟩
  | .regular t => Q.regular t

theorem regular_d (t : Option ℂ) : (Q.regular t).d = 1 := by
  cases t with
  | none => rfl
  | some t => simp only [Q.regular]; split <;> rfl

theorem Vertex.nonzero (v : Vertex) : v.form ≠ 0 := by
  intro h
  have hx (f : Q → ℂ) : f v.form = f 0 := congrArg f h
  cases v with
  | pure => exact one_ne_zero (hx Q.a)
  | triple => exact one_ne_zero (hx Q.d)
  | double => exact one_ne_zero (hx Q.c)
  | regular t => exact one_ne_zero ((regular_d t).symm.trans (hx Q.d))

def Vertex.algebra (v : Vertex) : Classes H := (exists_unique v.nonzero).exists.choose

theorem Vertex.has (v : Vertex) : Has v.algebra.out.val v.form :=
  (exists_unique v.nonzero).exists.choose_spec

theorem Vertex.eq_iff (v : Vertex) (X : Classes H) :
    X = v.algebra ↔ Has X.out.val v.form :=
  ⟨by rintro rfl; exact v.has,fun h ↦ (exists_unique v.nonzero).unique h v.has⟩

variable {A : LocalModel} {a b d r : ℂ}

theorem Has.weight (h : Has A (normal a b)) (hr : r ≠ 0) :
    Has A (normal (r^3*a) (r^2*b)) := by
  apply h.scale (t := r) hr one_ne_zero
  all_goals simp only [normal]; ring

theorem normalize_regular (h : Has A (normal a b)) : ∃ v : Vertex, Has A v.form := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b; exact ⟨.triple,h⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ (by decide : 0 < 2)
    have hn : r ≠ 0 := by rintro rfl; simp at hr; exact hb hr.symm
    refine ⟨.regular none,?_⟩
    simpa [hr,hb] using h.weight hn
  by_cases hb : b = 0
  · subst b
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 3)
    have hn : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr.symm
    refine ⟨.regular (some 0),?_⟩
    simpa [Vertex.form,Q.regular,hr,ha] using h.weight hn
  let r := b/a
  let t := b^3/a^2
  have hn : t ≠ 0 := div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha)
  have he : r^3*a = t := by unfold t r; field_simp; ring
  have hf : r^2*b = t := by unfold t r; field_simp; ring
  refine ⟨.regular (some t),?_⟩
  have hs := h.weight (show r ≠ 0 from div_ne_zero hb ha)
  rw [he,hf] at hs
  rwa [Vertex.form,Q.regular,if_neg hn]

end FiniteHilbert.TerminalQuartic
