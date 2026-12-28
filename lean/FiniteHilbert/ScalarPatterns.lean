import FiniteHilbert.ScalarFibres
import FiniteHilbert.AttachedWeights

/-! Count the classes with prescribed finite-root multiplicities,
directly in terms of representatives of the affine polynomial. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

variable {p : Profiles (deg n)} {x : Space n e} {y : Space n f} (hf : n+2 < f)
open Presentation

variable {r s : ℕ} {w : Vec r} {z : Vec s}

theorem key_algebra (hr : r ≤ n) (w : Vec r) :
    ∃ p : Profiles (deg n), key he (LongScalar.algebra (lower n) he.le w) = some p ∧
      p.val = paddedProfile (deg n) w := by
  obtain ⟨v,hv,hp⟩ := project_profile (target n) he (hn n) hr w
  let x : Punctured he := ⟨_,hv.nonzero⟩
  have hv' : map he x = (target n).map v := (graph (target n) he (hn n) x _).mpr hv
  exact ⟨_,key_val he x,by rw [hv',Diagram.key_map,hp]⟩

theorem key_algebra_iff (hr : r ≤ n) (hs : s ≤ n) (w : Vec r) (z : Vec s) :
    key he (LongScalar.algebra (lower n) he.le w) =
      key hf (LongScalar.algebra (lower n) hf.le z) ↔
      r = s ∧ profileData w = profileData z := by
  obtain ⟨p,hp,hu⟩ := key_algebra he hr w
  obtain ⟨q,hq,hv⟩ := key_algebra hf hs z
  rw [hp,hq,Option.some.injEq,Subtype.ext_iff,hu,hv,padded_iff (hb n) hr hs]

def pattern (k : Subfield ℂ) (w : Vec r) : Set (Space n e) :=
  {a | a ∈ vertices k n e ∧ ∃ z, SameProfile w z ∧ a = LongScalar.algebra (lower n) he.le z}

theorem pattern_iff (hr : r ≤ n) (w : Vec r) :
    a ∈ pattern he k w ↔ a ∈ vertices k n e ∧
      key he a = key he (LongScalar.algebra (lower n) he.le w) := by
  constructor
  · rintro ⟨ha,z,hz,rfl⟩
    exact ⟨ha,((key_algebra_iff he he hr hr w z).mpr ⟨rfl,profileData_eq.mpr hz⟩).symm⟩
  rintro ⟨ha,hk⟩
  rcases LongScalar.normal (lower n) he a with rfl|⟨s,hs,z,rfl⟩
  · obtain ⟨p,hp,_⟩ := key_algebra he hr w
    simp [hp] at hk
  obtain ⟨rfl,hz⟩ := (key_algebra_iff he he hr (by omega) w z).mp hk.symm
  exact ⟨ha,z,profileData_eq.mp hz,rfl⟩

def patternEquiv (k : Subfield ℂ) (hr : r ≤ n)
    (hp : key he (LongScalar.algebra (lower n) he.le w) = some p) :
    ↥(pattern he k w) ≃ Fibre he k (some p) where
  toFun a := ⟨⟨_,a.property.1⟩,((pattern_iff he hr w).mp a.property).2.trans hp⟩
  invFun x := ⟨_,(pattern_iff he hr w).mpr ⟨x.val.property,x.property.trans hp.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem small_integral (hr : r ≤ n) (w : Vec r) (hs : distinct w ≤ 2) :
    HasForm ℤ (LongScalar.algebra (lower n) he.le w) := by
  obtain ⟨v,hv,hp⟩ := project_profile (target n) he (hn n) hr w
  let x : Punctured he := ⟨_,hv.nonzero⟩
  have hv' : map he x = (target n).map v := (graph (target n) he (hn n) x _).mpr hv
  have hd' : distinct v ≤ 3 := (congrArg Prod.fst hp).trans_le
    (show distinct w + 1 ≤ 3 by omega)
  rw [integral_iff_rational,fieldRange_iff ℚ]
  exact core_mem he _ (.inr ⟨x,⟨v,hv'.symm,hd'⟩,rfl⟩)

theorem pattern_small (k : Subfield ℂ) (hr : r ≤ n) (w : Vec r) (hs : distinct w ≤ 2) :
    pattern he k w = {LongScalar.algebra (lower n) he.le w} := by
  obtain ⟨p,hp,hq⟩ := key_algebra he hr w
  have h₁ : p.val.1 ≤ 3 := (congrArg Prod.fst hq).trans_le
    (show distinct w + 1 ≤ 3 by omega)
  obtain ⟨j⟩ := fibre_small he k ⟨_,hp⟩ h₁
  let g := (patternEquiv he k hr hp).trans j
  have ha : LongScalar.algebra (lower n) he.le w ∈ pattern he k w :=
    (pattern_iff he hr w).mpr ⟨(small_integral he hr w hs).extend k,rfl⟩
  exact Set.Subset.antisymm
    (fun a h ↦ congrArg Subtype.val (g.injective (a₁ := ⟨a,h⟩) (a₂ := ⟨_,ha⟩)
      (Subsingleton.elim _ _))) (Set.singleton_subset_iff.mpr ha)

theorem pattern_large (k : Subfield ℂ) (hr : r ≤ n) (w : Vec r) (hs : 3 ≤ distinct w) :
    Nonempty (↥(pattern he k w) ≃ k) := by
  obtain ⟨p,hp,hq⟩ := key_algebra he hr w
  have h₁ : 4 ≤ p.val.1 := (show 4 ≤ distinct w + 1 by omega).trans_eq (congrArg Prod.fst hq).symm
  exact ⟨(patternEquiv he k hr hp).trans (fibre_large he k ⟨_,hp⟩ h₁).some⟩

include he in
theorem all_integral (hb' : n ≤ 2) (a : Space n e) : HasForm ℤ a := by
  rcases LongScalar.normal (lower n) he a with rfl|⟨r,hr,w,rfl⟩
  · exact origin_integral he
  exact small_integral he (by omega) w ((distinct_le w).trans (by omega))

end Projection

end FiniteHilbert.LongScalar
