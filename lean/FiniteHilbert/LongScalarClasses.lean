import FiniteHilbert.LongScalarNormal
import FiniteHilbert.Classes
import FiniteHilbert.FormUpper

/-!
# All parameter tuples occur on the fixed Hilbert locus
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

variable (hd : 2 ≤ d) (he : d ≤ e)

def model (t : Coeff) : Locus (hilbert d e) :=
  ⟨law (frame hd he) (rows t),by
    obtain ⟨A,ha⟩ := realizable hd he
    obtain ⟨x,y,h⟩ := adapt hd he ha
    obtain ⟨s,hw⟩ := h.present
    exact mem_of_one _ hd he ((hw.models (frame hd he) ha hd he).mem_X ha) _⟩

def point (t : Coeff) : Classes (hilbert d e) := ofLaw (model hd he t)

theorem point_iff {a : Classes (hilbert d e)} :
    a = point hd he t ↔ ∃ x y, Presented a.out.val x y e d (rows t) := by
  rw [point,eq_ofLaw_iff]
  constructor
  · intro h
    exact of_models (frame hd he) hd he (ends he a.out.property).2
      (Parameters.change_model (rep_models a) h)
  rintro ⟨x,y,h⟩
  exact (isomorphic_iff_lawOrbit (rep_models a)
    (h.models (frame hd he) a.out.property hd he)).mp ⟨AlgEquiv.refl⟩

theorem onto : Function.Surjective (point hd he) := by
  intro a
  obtain ⟨x,y,h⟩ := adapt hd he a.out.property
  obtain ⟨t,ht⟩ := h.present
  exact ⟨t,((point_iff hd he).mpr ⟨x,y,ht⟩).symm⟩

theorem common_model :
    point hd he s = point hd he t ↔
    ∃ (A : LocalModel) (x y X Y : A.carrier), HasHilbert A (hilbert d e) ∧
      Presented A x y e d (rows s) ∧ Presented A X Y e d (rows t) := by
  constructor
  · intro h
    obtain ⟨x,y,hx⟩ := (point_iff hd he (a := point hd he s)).mp rfl
    obtain ⟨X,Y,hX⟩ := (point_iff hd he).mp h
    exact ⟨_,x,y,X,Y,(point hd he s).out.property,hx,hX⟩
  rintro ⟨A,x,y,X,Y,ha,hx,hX⟩
  exact (ofLaw_eq_iff _ _).mpr ((isomorphic_iff_lawOrbit
    (hx.models (frame hd he) ha hd he) (hX.models (frame hd he) ha hd he)).mp
      ⟨AlgEquiv.refl⟩)

include hd in
theorem top_expansion (hl : d < e) (h : Presented A x y e d t) (a b : A.carrier) :
    (a*x+b*y)^e = a^e*x^e := by
  rw [add_pow,Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [mul_pow]
  intro i hi hn
  rw [Finset.mem_range] at hi
  rw [mul_pow,mul_pow,mul_mul_mul_comm,h.vanish (by omega) (by omega) (by omega),
    mul_zero,zero_mul]

include hd in
theorem adapted_of_presented (hl : d < e) (ha : HasHilbert A (hilbert d e))
    (h : Presented A x y e d (rows t)) : Adapted A x y d e := by
  obtain ⟨hm,hn⟩ := ends hl.le ha
  obtain ⟨z,hz,hp⟩ := exists_top hm
  obtain ⟨a,b,rfl⟩ := h.gen.write z hz
  rw [top_expansion hd hl h] at hp
  have hx := right_ne_zero_of_mul hp
  refine ⟨h.gen,chain_of_power (by omega) hl.le (rank_d hl.le ha) hm hn h.gen.left
    (lower_nonzero h.gen.left hx hn hl.le),?_⟩
  simpa only [pow_one,rows_one,zero_smul] using h.top (d-1) 1 (by decide) (by omega)

end FiniteHilbert.LongScalar
