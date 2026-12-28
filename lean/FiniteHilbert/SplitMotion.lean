import FiniteHilbert.ProfileReindex
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Moving one block of a divisor through the base field while three
fixed points rule out all ordered projective identifications. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
open Cardinal

theorem embed_blocks (k : Subfield ℂ) (u : Vec d) :
    ∃ e : Set.range u → k, Function.Injective e := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range u)
  exact ⟨fun x ↦ ((e x).val : k),fun _ _ h ↦ e.injective (Fin.ext (Nat.cast_injective h))⟩

theorem avoid_finite (T : Set k) (ht : T.Finite) :
    ∃ p : k → k, Function.Injective p ∧ ∀ i, p i ∉ T := by
  have h := mk_compl_of_infinite T (ht.lt_aleph0.trans_le (aleph0_le_mk _))
  obtain ⟨f⟩ := Cardinal.eq.mp h.symm
  exact ⟨fun t ↦ (f t).val,Subtype.val_injective.comp f.injective,fun t ↦ (f t).property⟩

theorem split_motion (k : Subfield ℂ) (hs : 4 ≤ distinct u) :
    ∃ q : k → Vec d, (∀ t, Set.range (q t) ⊆ (k : Set ℂ)) ∧
      (∀ t, SameBlocks u (q t)) ∧ ∀ s t, q t ∈ images (q s) → s = t := by
  have hd := distinct_le u
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨j,l,ht⟩ := triple_at (u := u) (by omega) i
  obtain ⟨m,hmi,hmj,hml⟩ := fourth_point hs i j l
  obtain ⟨e,he⟩ := embed_blocks k u
  obtain ⟨f,hf,hne⟩ := avoid_finite (Set.range e) (Set.finite_range e)
  let g (t : k) (p : Set.range u) : k := if p.val = u m then f t else e p
  have hg (t) : Function.Injective (g t) := by
    intro p q h
    unfold g at h
    split_ifs at h with hp hq hq
    · exact Subtype.ext (hp.trans hq.symm)
    · exact (hne t ⟨q,h.symm⟩).elim
    · exact (hne t ⟨p,h⟩).elim
    exact he h
  let Q (t : k) : Vec d := (Subtype.val ∘ g t) ∘ slot u
  have hb (t) : SameBlocks u (Q t) := slot_blocks (Subtype.val_injective.comp (hg t))
  refine ⟨Q,?_,hb,?_⟩
  · rintro t _ ⟨a,rfl⟩
    exact (g t (slot u a)).property
  intro s t h
  have hp (a : Fin d) (ha : u m ≠ u a) : Q t a = Q s a := by
    simp [Q,g,slot,ha.symm]
  have heq := images.fixed h ((hb s).triple ht) (hp _ hmi) (hp _ hmj) (hp _ hml)
  apply hf
  apply Subtype.ext
  simpa [Q,g,slot] using congrFun heq m

end FiniteHilbert.BinaryForms
