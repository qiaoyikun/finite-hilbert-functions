import FiniteHilbert.CompanionInverse
import FiniteHilbert.AffinePencilFibers

/-! Transport fibers between the two pencils and decide the omitted parameter. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ} {t : Parameter}

def companionFiber (t : Parameter) := {w | Pencil.law w ∈ orbit (generic t)}

theorem companion_iff (β : Law 6) (w : ℂ) :
    Pencil.law w ∈ lawOrbit β ↔ family (toSlope w) ∈ lawOrbit β := by
  have h : family (toSlope w) ∈ lawOrbit (Pencil.law w) := by
    rw [companion_orbit]
    exact lawOrbit_refl _
  exact ⟨fun k ↦ lawOrbit_trans k h,fun k ↦ lawOrbit_trans k (lawOrbit_symm h)⟩

theorem companion_repeated : {w | Pencil.law w ∈ orbit (discrete 3)} = ({0,1} : Set ℂ) := by
  ext w
  change Pencil.law w ∈ lawOrbit _ ↔ _
  rw [companion_iff]
  change family (toSlope w) ∈ orbit (discrete 3) ↔ _
  rw [bad_iff,to_good]
  simp only [not_and_or,not_not,Set.mem_insert_iff,Set.mem_singleton_iff]

theorem in_companion : w ∈ companionFiber t ↔ toSlope w ∈ fiber t :=
  (companion_iff _ _).trans family_iff

theorem fiber_ne_two (h : x ∈ fiber t) : x ≠ 2 := by
  obtain ⟨hx,_⟩ := mem_fiber.mp h
  exact hx.2.2

theorem from_inj (t : Parameter) : Set.InjOn fromSlope (fiber t) :=
  (show Set.LeftInvOn toSlope fromSlope (fiber t) from fun _ h ↦ to_from (fiber_ne_two h)).injOn

theorem from_avoids (t : Parameter) : -1 ∉ fromSlope '' fiber t := by
  rintro ⟨x,hx,he⟩
  exact from_ne (fiber_ne_two hx) he

theorem pole_mem (t : Parameter) : -1 ∈ companionFiber t ↔ t.val = none := by
  rw [in_companion]
  change label (toSlope (-1)) = t.val ↔ _
  have h : label (toSlope (-1)) = none := by norm_num [toSlope,label_formula,q]
  rw [h,eq_comm]

theorem companion_fiber (t : Parameter) : companionFiber t =
    if t.val = none then insert (-1) (fromSlope '' fiber t) else fromSlope '' fiber t := by
  ext w
  by_cases hw : w = -1
  · subst w
    rw [pole_mem]
    split <;> simp_all only [Set.mem_insert_iff,true_or,eq_self_iff_true,from_avoids]
  have hi : w ∈ companionFiber t ↔ w ∈ fromSlope '' fiber t := by
    rw [in_companion]
    refine ⟨fun h ↦ ⟨_,h,from_to hw⟩,?_⟩
    rintro ⟨x,hx,rfl⟩
    rwa [to_from (fiber_ne_two hx)]
  split <;> simp [hi,hw]

end FiniteHilbert.Segre.Four.Chart
