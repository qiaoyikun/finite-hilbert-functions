import FiniteHilbert.CrossArrows

/-!
# Detecting arrows in all generic pairs by one finite diagram

The two orientations between fibres are labelled separately.
Reversing the pair can change the source and target classes.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters.LinearParameters

open Plane

variable {H : HF} {p : LinearParameters H 1} {x y : ℂ}

def crossArrow (p : LinearParameters H 1) (x y : ℂ) :=
  ∃ (a : p.atValue x) (b : p.atValue y), Arrow a.val b.val

def PairRule.sampleArrow (R : PairRule p) := p.crossArrow R.a R.b

theorem PairRule.cross_iff (R : PairRule p) (h : value R.g x y ≠ 0) :
    p.crossArrow x y ↔ R.sampleArrow := by
  have cmp {u v s t : ℂ} (hu : value R.g u v ≠ 0) (hs : value R.g s t ≠ 0)
      (he : p.crossArrow u v) : p.crossArrow s t := by
    obtain ⟨a,b,hab⟩ := he
    obtain ⟨e,f,hc⟩ := R.transfer hu hs
    exact ⟨e.iso a,f.iso b,(hc a b).2.mpr hab⟩
  exact ⟨cmp h R.sample.2.2.2,cmp R.sample.2.2.2 h⟩

theorem PairRule.both (R : PairRule p) (ha : R.sampleArrow) (h : value R.g x y ≠ 0) :
    p.crossArrow x y ∧ p.crossArrow y x :=
  ⟨(R.cross_iff h).mpr ha,(R.cross_iff ((R.good.symm _ _).trans_ne h)).mpr ha⟩

theorem PairRule.all_on_curve (R : PairRule p) :
    ¬ R.sampleArrow ↔
      ∀ a b : Classes H, Arrow a b → value R.g (scalar H p.rows a) (scalar H p.rows b) = 0 := by
  constructor
  · intro hn a b hab
    by_contra h
    exact hn ((R.cross_iff h).mp ⟨⟨a,p.mem_atValue a⟩,⟨b,p.mem_atValue b⟩,hab⟩)
  rintro h ⟨a,b,hab⟩
  have he := h _ _ hab
  rw [scalar_at a.property,scalar_at b.property] at he
  exact R.sample.2.2.2 he

theorem finite_values (p : LinearParameters H 1) {S : Set ℂ} (h : S.Finite) :
    {a | scalar H p.rows a ∈ S}.Finite :=
  (h.biUnion fun t _ ↦ p.scalar_finite t).subset fun _ ha ↦ Set.mem_iUnion₂.mpr ⟨_,ha,rfl⟩

theorem PairRule.records_infinite (R : PairRule p) (ha : R.sampleArrow)
    (hx : x ∉ exceptional R.g) :
    (∃ a : p.atValue x, Infinite (Targets a.val)) ∧
    (∃ b : p.atValue x, Infinite (Sources b.val)) := by
  obtain ⟨y,hy⟩ := (partners_finite hx).exists_notMem
  obtain ⟨⟨a,b,hab⟩,⟨c,d,hcd⟩⟩ := R.both ha hy
  obtain ⟨e⟩ := (R.arrow hy (a := a) (b := b) hab).2.1
  obtain ⟨f⟩ := (R.arrow ((R.good.symm _ _).trans_ne hy) (a := c) (b := d) hcd).2.2
  exact ⟨⟨a,Infinite.of_injective e.symm e.symm.injective⟩,
    ⟨d,Infinite.of_injective f.symm f.symm.injective⟩⟩

end FiniteHilbert.Parameters.LinearParameters
