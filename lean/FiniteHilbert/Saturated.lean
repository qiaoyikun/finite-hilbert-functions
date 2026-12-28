import FiniteHilbert.OrbitDimension
import Mathlib.Order.OrderIsoNat

/-!
# Saturated chains without a finiteness assumption on the set of classes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H : HF}

theorem descending (H : HF) : WellFoundedLT (Classes H) :=
  (dimension_strictMono H).wellFoundedLT

theorem ascending (H : HF) : WellFoundedGT (Classes H) := by
  obtain ⟨n,hn⟩ := exists_law_bound (radicalDim H)
  have hm (x : Classes H) : orbitDimension x ≤ n :=
    natDim_le_natDim.mp ((orbitDimension_spec x).ge.trans (hn _))
  have ha : StrictAnti (fun x : Classes H ↦ n-orbitDimension x) := by
    intro x y h
    have := hm y
    have := dimension_strictMono H h
    dsimp
    omega
  exact ha.wellFoundedGT

/-- Each strict step consumes at least one dimension. -/
theorem chain_bound (f : ℕ → Classes H) (n : ℕ) (h : ∀ i < n, f i < f (i+1)) :
    orbitDimension (f 0) + n ≤ orbitDimension (f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (fun i hi ↦ h _ (by omega))
    have := dimension_strictMono H (h n (by omega))
    omega

theorem saturated {x y : Classes H} (h : y ≤ x) :
    ∃ (f : ℕ → Classes H) (n : ℕ), f 0 = y ∧ f n = x ∧
      (∀ i < n, Arrow (f (i+1)) (f i)) ∧ n ≤ orbitDimension x - orbitDimension y := by
  haveI := descending H
  haveI := ascending H
  obtain ⟨f,hy,n,hx,hf⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le h
  refine ⟨f,n,hy,hx,hf,?_⟩
  have hd := chain_bound f n fun i hi ↦ (hf i hi).lt
  rw [hy,hx] at hd
  omega

theorem paths_all (x y : Classes H) :
    Relation.ReflTransGen Arrow x y ↔ y ≤ x := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact h.1.le.trans ih
  intro h
  obtain ⟨f,n,rfl,rfl,hf,hbound⟩ := saturated h
  clear h hbound
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact .head (hf n (by omega)) (ih fun i hi ↦ hf i (by omega))

theorem closed_below (x : Classes H) :
    ∃ y, ClosedOrbit y ∧ Relation.ReflTransGen Arrow x y := by
  haveI := descending H
  obtain ⟨y,hy,hm⟩ := wellFounded_lt.has_min (Set.Iic x) ⟨x,le_refl x⟩
  refine ⟨y,(closedOrbit_iff y).mpr ?_,(paths_all x y).mpr hy⟩
  exact isMin_iff_forall_not_lt.mpr fun z hz ↦ hm z (hz.le.trans hy) hz

theorem maximal_above (x : Classes H) :
    ∃ y, IsMax y ∧ Relation.ReflTransGen Arrow y x := by
  haveI := ascending H
  obtain ⟨y,hy,hm⟩ := wellFounded_gt.has_min (Set.Ici x) ⟨x,le_refl x⟩
  refine ⟨y,isMax_iff_forall_not_lt.mpr ?_,(paths_all y x).mpr hy⟩
  exact fun z hz ↦ hm z (le_trans hy hz.le) hz

end FiniteHilbert
