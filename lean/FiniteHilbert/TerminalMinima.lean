import FiniteHilbert.TerminalEntries
import FiniteHilbert.TerminalGraph

/-!
# Minimal numerical labels separate the two members of a terminal pair

The minimum is intrinsic to the set of values, with no prescribed
bijection of the underlying sets of classes.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def least {α : Type*} (f : α → ℕ) := sInf (Set.range f)

private theorem least_shift {α β : Type*} (w : Nonempty α) (t : α ≃ β)
    (f : α → ℕ) (g : β → ℕ) (m : ℕ) (hm : ∀ a, g (t a) = f a + m) :
    least g = least f + m := by
  haveI : Nonempty β := w.map t
  obtain ⟨x,hx⟩ := Nat.sInf_mem (Set.range_nonempty f)
  obtain ⟨b,hb⟩ := Nat.sInf_mem (Set.range_nonempty g)
  obtain ⟨y,rfl⟩ := t.surjective b
  apply le_antisymm
  · exact Nat.sInf_le ⟨t x,(hm x).trans (congrArg (· + m) hx)⟩
  exact (Nat.add_le_add_right (Nat.sInf_le (s := Set.range f) ⟨y,rfl⟩) m).trans_eq
    ((hm y).symm.trans hb)

def leastAut (H : HF) := least (fun a : Classes H ↦ derivations a)

def leastOrbit (H : HF) := least (fun a : Classes H ↦ orbitDimension a)

include h

theorem minima (hle : lastSize H ≤ lastSize K) :
    leastAut K = leastAut H + embDim H * (lastSize K-lastSize H) ∧
    leastOrbit K = leastOrbit H + (lastSize K-lastSize H) *
      (radicalDim H+radicalDim K-embDim H) := by
  have hx : Nonempty (Classes H) := h.left.exists_space.map classOf
  exact ⟨least_shift hx h.dualEquiv _ _ _ (fun a ↦ (h.dual_shifts hle a).1),
    least_shift hx h.dualEquiv _ _ _ (fun a ↦ (h.dual_shifts hle a).2)⟩

theorem strict_minima (hlt : lastSize H < lastSize K) :
    leastAut H < leastAut K ∧ leastOrbit H < leastOrbit K := by
  obtain ⟨ha,ho⟩ := h.minima hlt.le
  have hn := h.emb_positive
  have hd := h.radical_le hlt.le
  have h₁ := emb_le_rad H
  have h₂ : 0 < lastSize K-lastSize H := by omega
  have h₃ : 0 < radicalDim H+radicalDim K-embDim H := by omega
  rw [ha,ho]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hn h₂),
    Nat.lt_add_of_pos_right (Nat.mul_pos h₂ h₃)⟩

theorem leastAut_eq : leastAut H = leastAut K ↔ H = K := by
  refine ⟨fun he ↦ ?_,congrArg leastAut⟩
  rcases lt_trichotomy (lastSize H) (lastSize K) with ht|ht|ht
  · exact ((h.strict_minima ht).1.ne he).elim
  · exact h.entries_iff.mpr ht
  exact ((h.flip.strict_minima ht).1.ne he.symm).elim

theorem leastOrbit_eq : leastOrbit H = leastOrbit K ↔ H = K := by
  refine ⟨fun he ↦ ?_,congrArg leastOrbit⟩
  rcases lt_trichotomy (lastSize H) (lastSize K) with ht|ht|ht
  · exact ((h.strict_minima ht).2.ne he).elim
  · exact h.entries_iff.mpr ht
  exact ((h.flip.strict_minima ht).2.ne he.symm).elim

theorem recognition :
    (∃ f : Classes H ≃ Classes K,
      (∀ a, derivations (f a) = derivations a) ∨
      (∀ a, orbitDimension (f a) = orbitDimension a)) ↔ H = K := by
  have hx : Nonempty (Classes H) := h.left.exists_space.map classOf
  constructor
  · rintro ⟨f,hf|hf⟩
    · exact h.leastAut_eq.mp (least_shift hx f derivations derivations 0 hf).symm
    · exact h.leastOrbit_eq.mp (least_shift hx f orbitDimension orbitDimension 0 hf).symm
  rintro rfl
  exact ⟨Equiv.refl _,Or.inl fun _ ↦ rfl⟩

end FiniteHilbert.Terminal.Paired
