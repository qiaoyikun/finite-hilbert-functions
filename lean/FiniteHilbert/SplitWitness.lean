import FiniteHilbert.SplitElementary

/-! Every finite unary solution set over the retained parameters is
unchanged. Every infinite one has the cardinality of the base field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open FirstOrder Diagrams
variable {n : ℕ} {A B : Set (Classes H)}

theorem exchange_formula (p : language.BoundedFormula Empty (n+1)) (t : Fin n → Classes H) :
    Exchangeable (Set.range t) {a | p.Realize default (Fin.snoc t a)} :=
  fun _ ha hx _ hy h ↦ (h.replace p t hx hy).mpr ha

theorem ExchangeSystem.witness_count (h : ExchangeSystem k S)
    (hs : S ⊆ {a | count k a = 0}) (p : language.BoundedFormula Empty (n+1))
    (t : Fin n → Classes H) (ht : ∀ i, t i ∈ S) :
    let A := {a | p.Realize default (Fin.snoc t a)}
    (A.Finite → A ⊆ S) ∧ (A.Infinite → Nonempty (↥(A ∩ S) ≃ k)) := by
  have hp : Set.range t ⊆ S := by rintro _ ⟨i,rfl⟩; exact ht _
  exact ⟨h.retain_finite (Set.finite_range t) hp (exchange_formula p t),
    h.retain_infinite hs (Set.finite_range t) (exchange_formula p t)⟩

theorem Diagram.witness_count (hd : 0 < d) (h : D.split k ⊆ S)
    (hs : S ⊆ {a | count k a = 0}) (p : language.BoundedFormula Empty (n+1))
    (t : Fin n → Classes H) (ht : ∀ i, t i ∈ S) :
    let A := {a | p.Realize default (Fin.snoc t a)}
    (A.Finite → A ⊆ S) ∧ (A.Infinite → Nonempty (↥(A ∩ S) ≃ k)) :=
  (D.exchange hd h).witness_count hs p t ht

theorem ExchangeSystem.retained_size (h : ExchangeSystem k S)
    (hs : S ⊆ {a | count k a = 0}) (hb : B.Finite) (hp : B ⊆ S) (he : Exchangeable B A) :
    (A ∩ S).encard = A.encard := by
  rcases A.finite_or_infinite with hf|hi
  · rw [Set.inter_eq_self_of_subset_left (h.retain_finite hb hp he hf)]
  obtain ⟨e⟩ := h.retain_infinite hs hb he hi
  rw [hi.encard_eq,Set.encard_eq_top_iff,← Set.infinite_coe_iff]
  exact e.infinite_iff.mpr inferInstance

theorem Diagram.retained_size (hd : 0 < d) (h : D.split k ⊆ S)
    (hs : S ⊆ {a | count k a = 0}) (hb : B.Finite) (hp : B ⊆ S) (he : Exchangeable B A) :
    (A ∩ S).encard = A.encard :=
  (D.exchange hd h).retained_size hs hb hp he

end FiniteHilbert.BinaryForms
