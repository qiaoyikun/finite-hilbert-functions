import FiniteHilbert.FlagPaths
import FiniteHilbert.Ranks

/-!
# The support of the flag counts is exactly the maximal chain lengths
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-- Continue a finite path constantly after its final index. -/
def extendPath (f : Fin (d+1) → P) (i : ℕ) : P :=
  f ⟨min i d, Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [PartialOrder P] in
@[simp] theorem extendPath_val (f : Fin (d+1) → P) (i : Fin (d+1)) :
    extendPath f i.val = f i :=
  congrArg f (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

theorem FullPath.extend {f : Fin (d+1) → P} (h : FullPath f) (i : ℕ) (hi : i < d) :
    extendPath f i ⋖ extendPath f (i+1) := by
  let u : Fin d := ⟨i,hi⟩
  change extendPath f u.castSucc.val ⋖ extendPath f u.succ.val
  rw [extendPath_val,extendPath_val]
  exact h.2.2 u

theorem sized_iff (P : Type*) [PartialOrder P] (d : ℕ) :
    Nonempty (Sized P (d+1)) ↔ HasLength P d := by
  rw [← Equiv.nonempty_congr (pathEquiv P d)]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨extendPath f,(extendPath_val f 0).symm ▸ h.1,
      (extendPath_val f (Fin.last d)).symm ▸ h.2.1,h.extend⟩
  rintro ⟨f,hb,ht,h⟩
  exact ⟨fun i ↦ f i.val,hb,ht,fun i ↦ h _ i.isLt⟩

theorem multiplicity_pos (P : Type*) [PartialOrder P] [Finite P] (d : ℕ) :
    0 < multiplicity P d ↔ HasLength P d := by
  rw [← sized_iff,multiplicity,Nat.card_pos_iff,and_iff_left (by infer_instance)]

variable [Finite P] [Nonempty P]

theorem pure {d : ℕ} (h : ∀ m, HasLength P m → m = d) :
    multiplicity P d = Nat.card (Flag P) := by
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun s ↦ ?_)
  have hp := Set.ncard_pos (s := (s : Set P)) (Set.toFinite _) |>.mpr (flag_nonempty s)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact hm.trans (congrArg Nat.succ (h m ((sized_iff P m).mp ⟨s,hm⟩)))

end FiniteHilbert.Flags
