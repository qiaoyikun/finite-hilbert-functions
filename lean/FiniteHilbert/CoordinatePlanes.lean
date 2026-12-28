import FiniteHilbert.InvariantFibers

/-!
# Coordinate planes over subfields

An entry is free at a position labelled none. Otherwise the label
specifies its value in the subfield. There are only countably many
planes over the prime field.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ}

def plane (p : ι → Option k) : Set (ι → ℂ) :=
  {x | ∀ i c, p i = some c → x i = (c : ℂ)}

theorem plane_def [Finite ι] (p : ι → Option k) : ConstructibleSet (plane p) := by
  let U (i : ι) := {x : ι → ℂ | ∀ c, p i = some c → x i = (c : ℂ)}
  have hu (i : ι) : ConstructibleSet (U i) := by
    cases h : p i with
    | none => simpa [U,h] using (constructible_univ (ι := ι))
    | some c =>
      simpa only [U,h,Option.some.injEq,forall_eq',Function.id_def] using
        (constructible_eq (PolyOn.coord (id : (ι → ℂ) → _) i) (PolyOn.const id (c : ℂ)))
  convert constructible_iInter hu using 1
  ext x
  rw [Set.mem_iInter]
  rfl

theorem plane_stable {K : Subfield ℂ} (h : k ≤ K) (p : ι → Option k) :
    Stable K ∅ (plane p) := by
  intro σ hσ x hx i c hc
  exact (congrArg σ (hx i c hc)).trans (hσ.1 _ (h c.property))

theorem plane_relabel (e : ι ≃ κ) (p : ι → Option k) (y : κ → ℂ) :
    y ∈ plane (p ∘ e.symm) ↔ y ∘ e ∈ plane p := by
  constructor
  · exact fun h i c hc ↦ h (e i) c (by simpa using hc)
  intro h j c hc
  simpa using h (e.symm j) c hc

theorem plane_step (p : ι → Option k) (a : Option k) (x : ι ⊕ Unit → ℂ) :
    x ∈ plane (Sum.elim p (fun _ ↦ a)) ↔
      x ∘ Sum.inl ∈ plane p ∧ ∀ c, a = some c → x (.inr ()) = (c : ℂ) := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (.inl i),h (.inr ())⟩
  rintro ⟨h,h'⟩ (i|⟨⟩)
  · exact h i
  exact h'

theorem prime_countable : Countable ↥(⊥ : Subfield ℂ) := by
  have h : ((⊥ : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
    show (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange from bot_le
  exact ((Set.countable_range _).mono h).to_subtype

end FiniteHilbert.Parameters
