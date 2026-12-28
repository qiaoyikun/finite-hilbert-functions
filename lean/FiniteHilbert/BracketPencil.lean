import FiniteHilbert.OddBracket
import FiniteHilbert.RootMatchTest

/-! Two integral specializations of the bracket pencil provide a change of
coordinates. The denominator can avoid an arbitrary finite list of points. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Brackets
open scoped Classical
variable {ι : Type} [Fintype ι] {r d : ℕ} {x l : ι → ℂ} {z : ℂ}
  {t : Orders r ι → ℂ} {u : Fin d → ℂ}

open BinaryForms

def line (x : ι → ℂ) (t : Orders r ι → ℂ) (z : ℂ) := combine t (bracket x z)
def slope (x : ι → ℂ) (t : Orders r ι → ℂ) := combine t (pairs x)

theorem line_eval (x : ι → ℂ) (t : Orders r ι → ℂ) (z w : ℂ) :
    (line x t z).eval w = (line x t 0).eval w + z * (slope x t).eval w := by
  simp only [line,slope,combine_eval,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold bracket
  ring

theorem line_at (x : ι → ℂ) (t : Orders r ι → ℂ) (p : Orders r ι) :
    (line x t (x (p none))).eval (t p) = 0 := by
  rw [line,combine_at,bracket,sub_self,zero_mul,zero_mul]

theorem slope_at (hx : Function.Injective x) (ht : Function.Injective t)
    (p : Orders r ι) : (slope x t).eval (t p) ≠ 0 := by
  rw [slope,combine_at]
  exact mul_ne_zero (pairs_ne hx p) (kernel_at ht p)

theorem line_ne [Nontrivial ι] (hx : Function.Injective x) (ht : Function.Injective t)
    (p : Orders r ι) (z : ℂ) : line x t z ≠ 0 := by
  obtain ⟨q,hq⟩ := bracket_ne hx p z
  intro he
  have h : (line x t z).eval (t q) = 0 := by rw [he,eval_zero]
  rw [line,combine_at] at h
  exact mul_ne_zero hq (kernel_at ht q) h

def ratio (x : ι → ℂ) (t : Orders r ι → ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  (line x t z).eval (a : ℂ) / (line x t z).eval (b : ℂ)

theorem coordinates [Nontrivial ι] (hx : Function.Injective x) (ht : Function.Injective t)
    (p : Orders r ι) (hu : Set.range x ⊆ Set.range u) :
    ∃ a b : ℕ, ratio x t a b ∘ u ∈ images u := by
  obtain ⟨b,hb⟩ := natural_avoid (fun i ↦ line x t (u i)) (fun i ↦ line_ne hx ht p _)
  let D := (line x t 0).eval (b : ℂ)
  let S := (slope x t).eval (b : ℂ)
  have he : C D * slope x t - line x t 0 * C S ≠ 0 := by
    obtain ⟨i,hi⟩ := hu (Set.mem_range_self (f := x) (p none))
    have hn := hb i
    rw [hi,line_eval] at hn
    have hz := line_at x t p
    rw [line_eval] at hz
    intro he
    have h := congrArg (eval (t p)) he
    simp only [eval_sub,eval_mul,eval_C,eval_zero] at h
    apply mul_ne_zero hn (slope_at hx ht p)
    change (D + x (p none)*S) * _ = _
    linear_combination h + S * hz
  obtain ⟨a,ha⟩ := natural_ne he
  rw [eval_sub,eval_mul,eval_C,eval_mul,eval_C] at ha
  refine ⟨a,b,(descent (RingHom.id ℂ) u (ratio x t a b ∘ u)).mpr
    ⟨_,_,S,D,sub_ne_zero.mp ha,fun i ↦ ?_⟩⟩
  dsimp only [Function.comp_apply,D,S,ratio]
  rw [← line_eval,← line_eval,div_mul_cancel₀ _ (hb i)]

end FiniteHilbert.Brackets
