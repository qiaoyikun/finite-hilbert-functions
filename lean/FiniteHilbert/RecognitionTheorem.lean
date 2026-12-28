import FiniteHilbert.RecognitionQuery

/-!
# Recognition on the actual degeneration orders

The input numbers come from the entire space of isomorphism classes
and its unique closed point. No naming or indexing of vertices is used.
-/

noncomputable section
open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

variable {K : HF} {z : Labels} {x : Triple}

def measure (q : Kind) (z : Labels) (a : Classes H) : Triple :=
  observe (q.get (Length.size H)) H.sum (orbitDimension a) (derivations a) z

theorem read_eq (q : Kind) (z : Labels) (r : Row H) :
    (encode r).read q z = measure q z r.smallestClass := by
  have he := closed_orbit r
  have ho : orbitDimension r.smallestClass = width r ^ 2 - (width r + excess r) := by
    rw [closed_derivations] at he
    omega
  simp only [measure,Answer.read,encode_eq,Length.size_of_row r,length_eq r,ho,closed_derivations]

theorem recognize (q : Kind) (z : Labels) (r : Row H) {a : Classes H} (ha : ClosedOrbit a) :
    recover q z (measure q z a) = some (encode r) := by
  rw [(r.closed_iff a).mp ha,← read_eq,recover_row]

theorem recover_iff (q : Kind) (z : Labels) (x : Triple) (H : HF) :
    (recover q z x).map (fun a ↦ a.solution.expand) = some H ↔
      Finite (Classes H) ∧ ∃ a : Classes H, ClosedOrbit a ∧ measure q z a = x := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hh,K,r,rfl⟩ := recover_sound ha
    change (coefficients r).expand = H at he
    rw [expand_eq] at he
    subst H
    exact ⟨((classification_theorem K).1.mpr ⟨r⟩).2,
      r.smallestClass,(r.closed_iff _).mpr rfl,(read_eq q z r).symm.trans hh⟩
  rintro ⟨hf,a,ha,rfl⟩
  obtain ⟨r⟩ := (classification_theorem H).1.mp ⟨⟨a⟩,hf⟩
  rw [recognize q z r ha,Option.map_some]
  exact congrArg some (expand_eq r)

theorem unique {a : Classes H} {b : Classes K} (h : Finite (Classes H))
    (g : Finite (Classes K)) (ha : ClosedOrbit a) (hb : ClosedOrbit b)
    (he : measure q z a = measure q z b) : H = K := by
  have hH := (recover_iff q z (measure q z b) H).mpr ⟨h,a,ha,he⟩
  have hK := (recover_iff q z (measure q z b) K).mpr ⟨g,b,hb,rfl⟩
  exact Option.some.inj (hH.symm.trans hK)

/-- Exact rejection criterion, including zero and inconsistent input. -/
theorem reject_iff (q : Kind) (z : Labels) (x : Triple) :
    recover q z x = none ↔ ∀ H : HF, Finite (Classes H) →
      ∀ a : Classes H, ClosedOrbit a → measure q z a ≠ x := by
  constructor
  · intro h H hf a ha he
    have := (recover_iff q z x H).mpr ⟨hf,a,ha,he⟩
    simp [h] at this
  intro h
  cases he : recover q z x with
  | none => rfl
  | some a =>
    have hH := (recover_iff q z x a.solution.expand).mp (by rw [he]; rfl)
    obtain ⟨hf,b,hb,hx⟩ := hH
    exact (h _ hf b hb hx).elim

/-- There is no need to provide the length when both intrinsic labels
at the closed orbit are known. -/
theorem from_dimensions (q : Kind) {a : Classes H} {b : Classes K}
    (h : Finite (Classes H)) (g : Finite (Classes K))
    (ha : ClosedOrbit a) (hb : ClosedOrbit b)
    (hc : q.get (Length.size H) = q.get (Length.size K))
    (ho : orbitDimension a = orbitDimension b) (hr : derivations a = derivations b) :
    H = K := by
  apply unique (q := q) (z := .dimensions) h g ha hb
  simp only [measure,observe,hc,ho,hr]

theorem from_order {a : Classes H} (h : Finite (Classes H)) (ha : ClosedOrbit a)
    (e : Classes H ≃o Classes K)
    (ho : orbitDimension a = orbitDimension (e a))
    (hr : derivations a = derivations (e a)) : H = K := by
  have hb : ClosedOrbit (e a) := by
    rw [closedOrbit_iff]
    intro y hy
    obtain ⟨b,rfl⟩ := e.surjective y
    exact e.monotone ((closedOrbit_iff a).mp ha (e.le_iff_le.mp hy))
  exact from_dimensions .classes h (e.toEquiv.finite_iff.mp h) ha hb
    (Nat.card_congr e.toEquiv) ho hr

end FiniteHilbert.Recognition
