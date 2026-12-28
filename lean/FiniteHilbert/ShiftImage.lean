import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank sequences on the image of a shifted operator. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

def shift (T : End K U) (t : K) : End K U := T - t • 1

theorem shift_apply (T : End K U) (t : K) (x : U) :
    shift T t x = T x - t • x := rfl

def ranks (T : End K U) (t : K) (m : ℕ) :=
  finrank K (range (shift T t ^ m))

def part (T : End K U) (t : K) : End K (range (shift T t)) :=
  (shift T t).rangeRestrict.comp (range (shift T t)).subtype + t • 1

theorem part_apply (x : range (shift T t)) : (part T t x : U) = T x := by
  change shift T t x + t • (x : U) = _
  rw [shift_apply,sub_add_cancel]

theorem shifted_part (x : range (shift T t)) :
    shift (part T t) t x = (shift T t).rangeRestrict x := by
  apply Subtype.ext
  change (part T t x : U) - t • (x : U) = _
  rw [part_apply]
  rfl

theorem part_power (s : K) (m : ℕ) (x : range (shift T t)) :
    ((shift (part T t) s ^ m) x : U) = (shift T s ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,shift_apply,shift_apply]
    simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,part_apply,ih]

theorem part_same (T : End K U) (t : K) (m : ℕ) :
    ranks (part T t) t m = ranks T t (m+1) := by
  let A := shift T t
  have he : (range A).subtype.comp ((shift (part T t) t ^ m).comp A.rangeRestrict) =
      A^(m+1) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [pow_succ,End.mul_apply]
    exact part_power t m (A.rangeRestrict x)
  unfold ranks
  change _ = finrank K (range (A ^ (m+1)))
  rw [← he,range_comp,Submodule.finrank_map_subtype_eq,
    range_comp_of_range_eq_top _ A.range_rangeRestrict]

theorem ker_inside (T : End K U) (hs : s ≠ t) (m : ℕ) :
    ker (shift T s ^ m) ≤ range (shift T t) := by
  induction m with
  | zero =>
    intro x hx
    rw [mem_ker,pow_zero,End.one_apply] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  | succ m ih =>
    intro x hx
    rw [mem_ker,pow_succ,End.mul_apply] at hx
    have hi := (range (shift T t)).sub_mem (mem_range_self (shift T t) x)
      (ih (mem_ker.mpr hx))
    have he : shift T t x - shift T s x = (s-t) • x := by
      rw [shift_apply,shift_apply,sub_smul,sub_sub_sub_cancel_left]
    rw [he] at hi
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hs)).mp hi

theorem part_other (T : End K U) (hs : s ≠ t) (m : ℕ) :
    finrank K (ker (shift (part T t) s ^ m)) = finrank K (ker (shift T s ^ m)) := by
  have he : (ker (shift (part T t) s ^ m)).map (range (shift T t)).subtype =
      ker (shift T s ^ m) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_ker]
      change (shift T s ^ m) (y : U) = 0
      rw [← part_power s m y,show (shift (part T t) s ^ m) y = 0 from mem_ker.mp hy]
      rfl
    intro hx
    let y : range (shift T t) := ⟨x,ker_inside T hs m hx⟩
    refine ⟨y,mem_ker.mpr (Subtype.ext ?_),rfl⟩
    rw [part_power]
    exact mem_ker.mp hx
  rw [← he,Submodule.finrank_map_subtype_eq]

end FiniteHilbert.Operator
