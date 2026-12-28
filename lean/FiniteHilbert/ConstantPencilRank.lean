import FiniteHilbert.SingularBlockTest

/-! Characterize constant rank by the absence of a regular residual. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

def ConstantCorank (F : PairMap U) (j : ℕ) :=
  ∀ l : Dual ℂ (Vec 2), l ≠ 0 → nullity F l = j

theorem all_regular_zero (h : ConstantCorank (tensor A) 0) : n = 0 := by
  have hf := nullity_zero.mp (h first first_ne)
  obtain ⟨L,hL⟩ := Segre.record (op hf)
  have ha : SymSq.Fixed.Has A L := ⟨hf,hL⟩
  have hz : L = [] := by
    cases L with
    | nil => rfl
    | cons x xs =>
      obtain ⟨a,m⟩ := x
      have hh := (off_support ha a).mp (nullity_zero.mp (h _ (slope_ne a)))
      exact (hh (by simp [rootsOf])).elim
  rw [← ha.size_eq,hz,size_nil]

theorem least_nullity {L : List ℕ} (h : Compression.Decomposition A L H) :
    IsLeast {a | ∃ l : Dual ℂ (Vec 2), l ≠ 0 ∧ nullity (tensor A) l = a} L.length := by
  have hr := h.regular
  rw [singular_iff_nullity] at hr
  push_neg at hr
  obtain ⟨l,hl,hz⟩ := hr
  constructor
  · exact ⟨l,hl,by rw [total_nullity h hl]; omega⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [total_nullity h hv]
  omega

theorem constant_iff {L : List ℕ} (h : Compression.Decomposition A L H) :
    ConstantCorank (tensor A) j ↔ j = L.length ∧ r = 0 := by
  constructor
  · intro hc
    obtain ⟨l,hl,he⟩ := (least_nullity h).1
    have hj := (hc l hl).symm.trans he
    refine ⟨hj,all_regular_zero (A := H) fun v hv ↦ ?_⟩
    have := hc v hv
    rw [total_nullity h hv] at this
    omega
  rintro ⟨rfl,rfl⟩ v hv
  rw [total_nullity h hv]
  have hz : nullity (tensor H) v = 0 := by
    rw [nullity_zero,Regular]
    exact ⟨Function.injective_of_subsingleton _,fun y ↦ ⟨0,Subsingleton.elim _ _⟩⟩
  rw [hz,add_zero]

end FiniteHilbert.Segre.Kronecker
