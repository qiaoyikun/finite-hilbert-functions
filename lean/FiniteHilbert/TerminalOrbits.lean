import FiniteHilbert.TerminalAdjoint

/-!
# Complementary terminal layers on unmarked algebras
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H K : HF} {r : ℕ}

theorem Shape.orbit_iff (h : Shape H r) (a b : Space H) :
    classOf a = classOf b ↔ ∃ f : Move H, ∀ z, z ∈ plane a ↔ action f z ∈ plane b := by
  rw [eq_comm]
  change b ∈ fiber (classOf a) ↔ _
  rw [mem_fiber_iff]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun z ↦ ?_⟩
    rw [plane_mem,plane_mem,hf,action_val,
      Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
    exact ⟨fun hz ↦ ⟨_,hz,rfl⟩,fun ⟨w,hw,he⟩ ↦ (f.injective he) ▸ hw⟩
  rintro ⟨f,hf⟩
  refine ⟨f,Ideal.ext fun y ↦ ?_⟩
  rw [Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
  constructor
  · intro hy
    let z : W H := ⟨y,(h.subspace b.mem).1 hy⟩
    obtain ⟨x,hx⟩ := (action f).surjective z
    refine ⟨x.val,(hf x).mpr ?_,congrArg Subtype.val hx⟩
    rw [hx]
    exact hy
  rintro ⟨x,hx,rfl⟩
  exact (hf ⟨x,(h.subspace a.mem).1 hx⟩).mp hx

end FiniteHilbert.Terminal

namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem opposite_congr {a b : Space H} (he : classOf a = classOf b) :
    classOf (h.opposite a) = classOf (h.opposite b) := by
  obtain ⟨f,hf⟩ := (h.left.orbit_iff _ _).mp he
  symm
  rw [h.right.orbit_iff,plane_opposite,plane_opposite]
  exact h.move_perp f hf

theorem opposite_iff (a b : Space H) :
    classOf (h.opposite a) = classOf (h.opposite b) ↔ classOf a = classOf b := by
  refine ⟨fun he ↦ ?_,h.opposite_congr⟩
  simpa only [opposite_opposite] using h.flip.opposite_congr he

def dual (a : Classes H) : Classes K :=
  classOf (h.opposite ((classOf_surjective H a).choose))

theorem dual_class (a : Space H) : h.dual (classOf a) = classOf (h.opposite a) :=
  h.opposite_congr (classOf_surjective H _).choose_spec

@[simp] theorem dual_dual (a : Classes H) : h.flip.dual (h.dual a) = a := by
  obtain ⟨b,rfl⟩ := classOf_surjective H a
  rw [dual_class,dual_class,opposite_opposite]

def dualEquiv : Classes H ≃ Classes K :=
  ⟨h.dual,h.flip.dual,h.dual_dual,h.flip.dual_dual⟩

theorem fiber_iff (a : Classes H) (b : Space H) :
    h.opposite b ∈ fiber (h.dual a) ↔ b ∈ fiber a := by
  change classOf (h.opposite b) = h.dual a ↔ classOf b = a
  rw [← dual_class]
  exact h.dualEquiv.injective.eq_iff

end FiniteHilbert.Terminal.Paired
