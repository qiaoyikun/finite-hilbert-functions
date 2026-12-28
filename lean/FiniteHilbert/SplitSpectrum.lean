import FiniteHilbert.SlopeSubfield

/-! A simple class has a split spectrum over a subfield iff one normalized slope is in it. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}

def Split (k : Subfield ℂ) (t : Parameter) : Prop :=
  ∃ (s : Vec 4) (hs : Function.Injective s), (∀ i, s i ∈ k) ∧ simple hs = generic t

theorem fiber_nonempty (t : Parameter) : (fiber t).Nonempty := by
  obtain ⟨x,hx,e⟩ := generic_normal t
  exact ⟨x,mem_fiber.mpr ⟨hx,e⟩⟩

theorem slopes_mem (h : x ∈ k) (i : Fin 4) : slopes x i ∈ k := by
  fin_cases i
  · exact k.zero_mem
  · exact k.one_mem
  · change (2 : ℂ) ∈ k
    simpa using natCast_mem k 2
  exact h

theorem split_iff : Split k t ↔ ∃ x ∈ fiber t, x ∈ k := by
  constructor
  · rintro ⟨s,hs,hk,he⟩
    let v : Fin 4 → k := fun i ↦ ⟨s i,hk i⟩
    have hv : Function.Injective v := fun _ _ h ↦ hs (congrArg Subtype.val h)
    obtain ⟨l,hl,hm⟩ := chart_match k.subtype hv
    have hg : Good (l : ℂ) := by
      exact ⟨by exact_mod_cast hl.1,by exact_mod_cast hl.2.1,by
        intro h
        apply hl.2.2
        ext
        simpa [← one_add_one_eq_two] using h⟩
    have hh := ((simple_represents hs).eq_iff
      (simple_represents (good_iff.mp hg))).mpr hm
    exact ⟨l,mem_fiber.mpr ⟨hg,hh.symm.trans he⟩,l.property⟩
  rintro ⟨x,hx,hk⟩
  obtain ⟨h,e⟩ := mem_fiber.mp hx
  exact ⟨_,_,slopes_mem hk,e⟩

theorem split_all : Split k t ↔ fiber t ⊆ (k : Set ℂ) := by
  rw [split_iff]
  obtain ⟨x,hx⟩ := fiber_nonempty t
  exact ⟨fun ⟨_,h,hk⟩ ↦ fiber_subset h hk,fun h ↦ ⟨x,hx,h hx⟩⟩

end FiniteHilbert.Segre.Four.Chart
