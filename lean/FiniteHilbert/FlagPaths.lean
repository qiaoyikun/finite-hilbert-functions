import FiniteHilbert.FlagCounts
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Zorn

/-!
# Maximal chains of finite length as saturated paths

No finiteness assumption on the whole poset is required. In particular
a saturated path cannot be extended even by an element outside the
range used to construct it.
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P : Type*} [PartialOrder P] {d : ℕ} {f : Fin (d+1) → P}

/-- A path in increasing order, with d arrows. -/
def FullPath (f : Fin (d+1) → P) :=
  IsMin (f 0) ∧ IsMax (f (Fin.last d)) ∧ ∀ i : Fin d, f i.castSucc ⋖ f i.succ

theorem FullPath.strict (h : FullPath f) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ (h.2.2 i).lt

theorem FullPath.maxChain (h : FullPath f) : IsMaxChain (· ≤ ·) (Set.range f) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact (le_total i j).imp (fun e ↦ h.strict.monotone e) (fun e ↦ h.strict.monotone e)
  intro T hT he
  refine Set.Subset.antisymm he fun y hy ↦ ?_
  by_contra hn
  have ne (i) : f i ≠ y := fun e ↦ hn ⟨i,e⟩
  have cmp (i) : f i < y ∨ y < f i :=
    (hT.total (he (Set.mem_range_self i)) hy).imp
      (fun a ↦ a.lt_of_ne (ne i)) (fun a ↦ a.lt_of_ne (ne i).symm)
  have lt (i) : f i < y := by
    induction i using Fin.induction with
    | zero => exact (cmp _).resolve_right h.1.not_lt
    | succ i ih => exact (cmp _).resolve_right ((h.2.2 i).2 ih)
  exact h.2.1.not_lt (lt _)

def asFlag (p : {f : Fin (d+1) → P // FullPath f}) : Sized P (d+1) :=
  ⟨Flag.ofIsMaxChain _ p.property.maxChain,by
    change (Set.range p.val).ncard = d+1
    rw [← Set.image_univ,Set.ncard_image_of_injective _ p.property.strict.injective,
      Set.ncard_univ,Nat.card_fin]⟩

theorem asFlag_injective : Function.Injective (asFlag (P := P) (d := d)) := by
  intro p q h
  exact Subtype.ext ((p.property.strict.range_inj q.property.strict).mp
    (congrArg (fun t : Sized P (d+1) ↦ (t.val : Set P)) h))


theorem full_of_range (hf : StrictMono f) (s : Flag P) (he : Set.range f = (s : Set P)) :
    FullPath f := by
  have key (y : P) (h : ∀ i, y ≤ f i ∨ f i ≤ y) : ∃ i, f i = y := by
    change y ∈ Set.range f
    rw [he]
    apply Flag.mem_iff_forall_le_or_ge.mpr
    intro a ha
    obtain ⟨i,rfl⟩ := he.symm ▸ (show a ∈ (s : Set P) from ha)
    exact h i
  refine ⟨?_,?_,fun i ↦ ⟨hf (Fin.castSucc_lt_succ i),?_⟩⟩
  · intro y hy
    obtain ⟨j,rfl⟩ := key y (fun i ↦ Or.inl (hy.trans (hf.monotone (Fin.zero_le i))))
    exact hf.monotone (Fin.zero_le j)
  · intro y hy
    obtain ⟨j,rfl⟩ := key y (fun i ↦ Or.inr ((hf.monotone (Fin.le_last i)).trans hy))
    exact hf.monotone (Fin.le_last j)
  intro y hl hu
  have hc (j : Fin (d+1)) : y ≤ f j ∨ f j ≤ y := by
    by_cases h : j ≤ i.castSucc
    · exact Or.inr ((hf.monotone h).trans hl.le)
    exact Or.inl (hu.le.trans (hf.monotone (show i.succ ≤ j from lt_of_not_ge h)))
  obtain ⟨j,rfl⟩ := key y hc
  have h₁ := hf.lt_iff_lt.mp hl
  have h₂ := hf.lt_iff_lt.mp hu
  exact h₂.not_ge h₁


theorem asFlag_surjective : Function.Surjective (asFlag (P := P) (d := d)) := by
  classical
  rintro ⟨s,hs⟩
  letI : Fintype s := (Set.finite_of_ncard_ne_zero (hs.trans_ne (Nat.succ_ne_zero d))).fintype
  let e : Fin (d+1) ≃o s := Fintype.orderIsoFinOfCardEq s
    ((Nat.card_eq_fintype_card (α := s)).symm.trans hs)
  let f : Fin (d+1) → P := fun i ↦ (e i).val
  have hf : StrictMono f := fun _ _ h ↦ e.strictMono h
  have he : Set.range f = (s : Set P) := by
    ext y
    exact ⟨fun ⟨i,hi⟩ ↦ hi ▸ (show f i ∈ s from (e i).property),
      fun hy ↦ ⟨e.symm ⟨y,hy⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  exact ⟨⟨f,full_of_range hf s he⟩,Subtype.ext (Flag.ext he)⟩

/-- The equivalence sends a saturated path to its set of vertices. -/
def pathEquiv (P : Type*) [PartialOrder P] (d : ℕ) :
    {f : Fin (d+1) → P // FullPath f} ≃ Sized P (d+1) :=
  Equiv.ofBijective asFlag ⟨asFlag_injective,asFlag_surjective⟩

theorem range_pathEquiv (s : Sized P (d+1)) :
    Set.range (((pathEquiv P d).symm s).val) = (s.val : Set P) :=
  congrArg (fun t : Sized P (d+1) ↦ (t.val : Set P))
    ((pathEquiv P d).apply_symm_apply s)

end FiniteHilbert.Flags
