import FiniteHilbert.ScalarExchange

/-! The zero polynomial has no projective profile. Every other
profile is inherited from the binary diagram, without loss of
information about the affine multiplicities. -/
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

def key (x : Space n e) : Option (Profiles (deg n)) :=
  if h : x = origin (lower n) he.le then none else some ((target n).key (map he ⟨x,h⟩))

@[simp] theorem key_origin : key he (origin (lower n) he.le) = none := by
  simp [key]

theorem key_val (x : Punctured he) : key he x.val = some ((target n).key (map he x)) :=
  dif_neg x.property

theorem key_none : key he x = none ↔ x = origin (lower n) he.le := by
  by_cases h : x = origin (lower n) he.le
  · simp [h]
  rw [key_val he ⟨x,h⟩]
  simp [h]

theorem key_some : key he x = some p ↔ ∃ a : Punctured he,
    x = a.val ∧ (target n).key (map he a) = p := by
  constructor
  · intro h
    have hn : x ≠ origin (lower n) he.le := fun h' ↦ by simp [h'] at h
    rw [key_val he ⟨x,hn⟩,Option.some.injEq] at h
    exact ⟨_,rfl,h⟩
  rintro ⟨a,rfl,rfl⟩
  exact key_val _ _

theorem key_exists (p : Profiles (deg n)) :
    (∃ x : Space n e, key he x = some p) ↔ (∃ y : Space n f, key hf y = some p) := by
  have h : Set.range (map he) = Set.range (map hf) :=
    range_independent (target n) he (hn n) hf
  simp only [key_some]
  constructor
  · rintro ⟨_,a,rfl,rfl⟩
    obtain ⟨b,hb⟩ := (show map he a ∈ Set.range (map hf) from h ▸ Set.mem_range_self a)
    exact ⟨_,b,rfl,congrArg _ hb⟩
  rintro ⟨_,b,rfl,rfl⟩
  obtain ⟨a,ha⟩ := (show map hf b ∈ Set.range (map he) from h.symm ▸ Set.mem_range_self b)
  exact ⟨_,a,rfl,congrArg _ ha⟩

theorem strict {x' : Space n e} {y' : Space n f}
    (ha : key he x = key hf y) (hb' : key he x' = key hf y') :
    x < x' ↔ y < y' := by
  cases h : key hf y with
  | none =>
    rw [h] at ha
    rw [(key_none he).mp ha,(key_none hf).mp h]
    have hz : x' = origin (lower n) he.le ↔ y' = origin (lower n) hf.le := by
      rw [← key_none he,← key_none hf,hb']
    simp only [lt_iff_le_and_ne,least (lower n) he,least (lower n) hf,true_and,ne_eq,
      eq_comm (a := origin _ _),hz]
  | some p =>
    rw [h] at ha
    obtain ⟨a,rfl,h₁⟩ := (key_some he).mp ha
    obtain ⟨b,rfl,h₂⟩ := (key_some hf).mp h
    cases h' : key hf y' with
    | none =>
      rw [h'] at hb'
      rw [(key_none he).mp hb',(key_none hf).mp h']
      exact iff_of_false (not_lt_of_ge (least _ he _)) (not_lt_of_ge (least _ hf _))
    | some q =>
      rw [h'] at hb'
      obtain ⟨a',rfl,h₃⟩ := (key_some he).mp hb'
      obtain ⟨b',rfl,h₄⟩ := (key_some hf).mp h'
      exact ((heavy_lt (target n) he (hn n) (hb n) a a').symm.trans
        (key_strict (by have := hd n; omega) (h₁.trans h₂.symm) (h₃.trans h₄.symm))).trans
          (heavy_lt (target n) hf (hn n) (hb n) b b')

theorem shift (ha : key he x = key hf y) :
    fiberDimension x + f = fiberDimension y + e := by
  cases h : key hf y with
  | none =>
    rw [h] at ha
    rw [(key_none he).mp ha,(key_none hf).mp h,dim_zero _ he,dim_zero _ hf]
    omega
  | some p =>
    rw [h] at ha
    obtain ⟨a,rfl,h₁⟩ := (key_some he).mp ha
    obtain ⟨b,rfl,h₂⟩ := (key_some hf).mp h
    have hd' := key_dimension (h₁.trans h₂.symm)
    rw [dimension (target n) he (hn n) a,dimension (target n) hf (hn n) b]
    unfold map at hd'
    omega

end Projection

end FiniteHilbert.LongScalar
