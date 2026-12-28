import FiniteHilbert.SplitWitness

/-! The actual covers of the induced order have the same valencies.
Each infinite set of sources has size |k| in the subdiagram. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open Moduli

theorem sources_exchange (a : Classes H) : Exchangeable ∅ {b | Arrow b a} :=
  fun _ hx _ _ _ h ↦
    ⟨(h.below _).mp hx.1,fun _ hl hu ↦ hx.2 hl ((h.below _).mpr hu)⟩

theorem targets_exchange (a : Classes H) : Exchangeable ∅ {b | Arrow a b} :=
  fun _ hx _ _ _ h ↦
    ⟨(h.above _).mp hx.1,fun _ hl hu ↦ hx.2 ((h.above _).mpr hl) hu⟩

def restrictEquiv {p : Classes H → Prop} {q : S → Prop}
    (h : ∀ b, q b ↔ p b.val) : {b // q b} ≃ ↥({b | p b} ∩ S) where
  toFun b := ⟨b.val.val,(h _).mp b.property,b.val.property⟩
  invFun b := ⟨⟨b.val,b.property.2⟩,(h _).mpr b.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ExchangeSystem.valencies_over (h : ExchangeSystem k S)
    (hs : S ⊆ {a | count k a = 0})
    (har : ∀ a b : S, Arrow a b ↔ Arrow a.val b.val) (a : S) :
    ({b : S | Arrow b a}.encard,{b : S | Arrow a b}.encard) = valencies a.val := by
  have h₁ := h.retained_size hs Set.finite_empty (Set.empty_subset _) (sources_exchange a.val)
  have h₂ := h.retained_size hs Set.finite_empty (Set.empty_subset _) (targets_exchange a.val)
  let e₁ := restrictEquiv (p := fun b ↦ Arrow b a.val) (q := fun b : S ↦ Arrow b a)
    (fun b ↦ har b a)
  let e₂ := restrictEquiv (p := fun b ↦ Arrow a.val b) (q := fun b : S ↦ Arrow a b)
    (har a)
  exact Prod.ext ((ENat.card_congr e₁).trans h₁) ((ENat.card_congr e₂).trans h₂)

theorem Diagram.valencies_over (hd : 0 < d) (h : D.split k ⊆ S)
    (hs : S ⊆ {a | count k a = 0}) (a : S) :
    ({b : S | Arrow b a}.encard,{b : S | Arrow a b}.encard) = valencies a.val :=
  (D.exchange hd h).valencies_over hs (D.induced_arrow hd h) a

theorem ExchangeSystem.sources_over (h : ExchangeSystem k S)
    (hs : S ⊆ {a | count k a = 0})
    (har : ∀ a b : S, Arrow a b ↔ Arrow a.val b.val) (a : S) [hi : Infinite (Sources a.val)] :
    Nonempty ({b : S // Arrow b a} ≃ k) := by
  obtain ⟨e⟩ := h.retain_infinite hs Set.finite_empty (sources_exchange a.val)
    (Set.infinite_coe_iff.mp hi)
  exact ⟨(restrictEquiv (p := fun b ↦ Arrow b a.val) (q := fun b : S ↦ Arrow b a)
    (fun b ↦ har b a)).trans e⟩

theorem Diagram.sources_over (hd : 0 < d) (h : D.split k ⊆ S)
    (hs : S ⊆ {a | count k a = 0}) (a : S) [hi : Infinite (Sources a.val)] :
    Nonempty ({b : S // Arrow b a} ≃ k) :=
  (D.exchange hd h).sources_over hs (D.induced_arrow hd h) a

end FiniteHilbert.BinaryForms
