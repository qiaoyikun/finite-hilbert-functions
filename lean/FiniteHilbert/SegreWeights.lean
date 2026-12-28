import FiniteHilbert.SegreUnique
import FiniteHilbert.PencilRankTest

/-! The nullity at a projective point and the effect of changing the pencil generators. -/
noncomputable section
open FiniteHilbert.RegularPencil Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}

def weight (L : Blocks K) (r s : K) (j : ℕ) :=
  (L.map fun x ↦ if r + s*x.1 = 0 then min j x.2 else 0).sum

@[simp] theorem weight_nil (r s : K) (j : ℕ) : weight [] r s j = 0 := rfl
@[simp] theorem weight_cons (r s x : K) (n : ℕ) (L : Blocks K) (j : ℕ) :
    weight ((x,n)::L) r s j =
      (if r + s*x = 0 then min j n else 0) + weight L r s j := rfl

theorem weight_zero (ha : a ≠ 0) (L : Blocks K) (j : ℕ) :
    weight L a 0 j = 0 := by simp [weight,ha]

theorem weight_finite (hb : b ≠ 0) (L : Blocks K) (j : ℕ) :
    weight L a b j = profile L (-a/b) j := by
  have he (x : K) : a+b*x = 0 ↔ x = -a/b := by
    rw [eq_div_iff hb,mul_comm x]
    exact add_eq_zero_iff_neg_eq.trans eq_comm
  simp only [weight,profile,he]

theorem Records.power [FiniteDimensional K U] (h : Records T L)
    (hn : a ≠ 0 ∨ b ≠ 0) (j : ℕ) :
    powerRank T a b j + weight L a b j = size L := by
  by_cases hb : b = 0
  · subst b
    have ha := hn.resolve_right (not_not.mpr rfl)
    rw [weight_zero ha,add_zero,h.dim,powerRank,line,zero_smul,add_zero,smul_pow,
      range_smul _ _ (pow_ne_zero _ ha),one_pow]
    exact finrank_range_of_inj (f := (1 : End K U)) Function.injective_id
  have he : line T a b = b • shift T (-a/b) := by
    unfold line shift
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hb,neg_smul,sub_neg_eq_add,add_comm]
  rw [powerRank,he,smul_pow,range_smul _ _ (pow_ne_zero _ hb),weight_finite hb]
  exact h.balance _ _

def Avoids (L : Blocks K) (a b : K) : Prop := ∀ x ∈ L, a + b*x.1 ≠ 0

theorem avoids_iff (hv : valid L) : Avoids L a b ↔ weight L a b 1 = 0 := by
  induction L with
  | nil => simp [Avoids]
  | cons x L ih =>
    obtain ⟨x,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp hv
    rw [weight_cons,Nat.add_eq_zero,← ih hL]
    have he : (if a+b*x = 0 then min 1 m else 0) = 0 ↔ a+b*x ≠ 0 := by
      by_cases he : a+b*x = 0 <;> simp [he,min_eq_left (show 1 ≤ m by omega)]
    rw [he]
    simp [Avoids]

end FiniteHilbert.Segre
