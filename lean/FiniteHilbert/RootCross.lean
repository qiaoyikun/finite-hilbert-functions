import FiniteHilbert.RootBrackets

/-!
# A division-free test for the images of four points

The first three points provide a frame. Clearing denominators
also handles a fourth point equal to any of the first three.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def Triple {K : Type*} (a b c : K) := a ≠ b ∧ a ≠ c ∧ b ≠ c

def num {K : Type*} [Ring K] (a b c t : K) := (t-b)*(c-a)

def Cross {K : Type*} [Ring K] (a b c t x y z s : K) :=
  num a b c t * num y x z s = num b a c t * num x y z s

def normal {a b c : ℂ} (h : Triple a b c) : GL₂ :=
  frame ![-b*(c-a),-a*(c-b)] ![c-a,c-b] (by
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    apply sub_ne_zero.mp
    have he := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.1)
      (sub_ne_zero.mpr h.2.1.symm)) (sub_ne_zero.mpr h.2.2.symm)
    convert he using 1
    ring)

theorem normal_tip {a b c : ℂ} (h : Triple a b c) (t : ℂ) :
    normal h (tip t) = ![num a b c t,num b a c t] := by
  ext i
  fin_cases i <;> simp [normal,frame_apply,num] <;> ring

theorem cross_iff {a b c x y z t s : ℂ} (h : Triple a b c) (h' : Triple x y z) :
    Cross a b c t x y z s ↔
      OnLine (((normal h).trans (normal h').symm) (tip t)) s := by
  have he : Cross a b c t x y z s ↔
      bracket (normal h (tip t)) (normal h' (tip s)) = 0 := by
    rw [normal_tip,normal_tip,bracket,sub_eq_zero]
    rfl
  rw [he,← bracket_line]
  have hb := bracket_map (normal h') ((normal h').symm (normal h (tip t))) (tip s)
  rw [LinearEquiv.apply_symm_apply] at hb
  rw [hb,mul_eq_zero,or_iff_right (delta_ne _)]
  rfl

theorem cross_injective {a b c t s : ℂ} (h : Triple a b c) :
    Cross a b c t a b c s ↔ t = s := by
  rw [cross_iff h h]
  simp [OnLine,tip]

theorem pair_product {g : GL₂} (hg : Matches g.toLinearMap u v) (i j k l : Fin d) :
    (delta g)^2 * num (u i) (u j) (u k) (u l) =
      (g (tip (u i)) 0 * g (tip (u j)) 0 * g (tip (u k)) 0 * g (tip (u l)) 0) *
        num (v i) (v j) (v k) (v l) := by
  calc
    _ = (delta g * (u l-u j)) * (delta g * (u k-u i)) := by
      rw [num,pow_two]
      ac_rfl
    _ = _ := by
      rw [← head_product hg j l,← head_product hg i k,num]
      ac_rfl

theorem cross_of_images (hv : v ∈ images u) (i j k l : Fin d) :
    Cross (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l) := by
  obtain ⟨g,hg⟩ := hv
  unfold Cross
  apply mul_left_cancel₀ (pow_ne_zero 2 (delta_ne g))
  rw [← mul_assoc,← mul_assoc ((delta g)^2) (num (u j) _ _ _),
    pair_product hg i j k l,pair_product hg j i k l]
  ac_rfl

end FiniteHilbert.BinaryForms
