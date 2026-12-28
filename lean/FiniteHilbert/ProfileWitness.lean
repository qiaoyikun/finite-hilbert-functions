import FiniteHilbert.SplitSubdiagram

/-! Counting subsets invariant under exchanging two vertices with
the same profile, outside a finite set of parameters. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open Cardinal
variable {A B : Set (Classes H)}

def Diagram.small : Set (Classes H) := {a | ∃ u, D.map u = a ∧ distinct u ≤ 3}

theorem Diagram.small_finite : D.small.Finite := by
  choose r hr using D.onto
  let f (a : Classes H) (i j : Fin d) := r a i = r a j
  refine Set.Finite.of_injOn (f := f) (t := Set.univ) (fun _ _ ↦ trivial)
    ?_ Set.finite_univ
  intro a ha b _ he
  obtain ⟨u,hu,hs⟩ := ha
  have hp := D.profile ((hr a).trans hu.symm)
  have hb : SameBlocks (r a) (r b) := fun i j ↦ Iff.of_eq (congrFun (congrFun he i) j)
  exact (hr a).symm.trans ((D.few hb.profile (hp.1.trans_le hs)).trans (hr b))

theorem Diagram.avoid (k : Subfield ℂ) (hs : 4 ≤ distinct u) (hb : B.Finite) :
    ∃ f : k → Classes H, (∀ t, f t ∈ D.split k ∩ D.profileSet u) ∧
      (∀ t, f t ∉ B) ∧ ∀ a, (f ⁻¹' {a}).Finite := by
  obtain ⟨q,hq,h⟩ := D.motion k hs
  obtain ⟨p,hp,hb'⟩ := avoid_finite _ (hb.preimage' fun a _ ↦ h a)
  exact ⟨q ∘ p,fun i ↦ hq _,hb',fun a ↦ (h a).preimage (f := p) hp.injOn⟩

/-- Membership is preserved by interchanging vertices away from B. -/
def Exchangeable (B A : Set (Classes H)) : Prop :=
  ∀ x ∈ A, x ∉ B → ∀ y, y ∉ B → Twins x y → y ∈ A

/-- Finite sets of parameters may be avoided by a transposition.
Outside finitely many exceptional vertices a whole family of
replacements is available over the base. -/
structure ExchangeSystem (k : Subfield ℂ) (S : Set (Classes H)) : Prop where
  fresh : ∀ x ∉ S, ∀ B : Set (Classes H), B.Finite → ∃ y ∈ S, y ∉ B ∧ Twins x y
  many : ∃ C : Set (Classes H), C.Finite ∧ ∀ x ∉ C, ∀ B : Set (Classes H), B.Finite →
    ∃ f : k → Classes H, (∀ t, f t ∈ S ∧ f t ∉ B ∧ Twins x (f t)) ∧
      ∀ a, (f ⁻¹' {a}).Finite

theorem Diagram.exchange (hd : 0 < d) (h : D.split k ⊆ S) : ExchangeSystem k S := by
  refine ⟨?_,D.small,D.small_finite,?_⟩
  · intro a hn B hb
    obtain ⟨b,hb',he,ht⟩ := D.fresh hd k (fun hx ↦ hn (h hx)) B hb
    exact ⟨b,h hb',he,ht⟩
  intro a ha B hb
  obtain ⟨u,rfl⟩ := D.onto a
  have hu : 4 ≤ distinct u := Nat.lt_of_not_ge fun h' ↦ ha ⟨_,rfl,h'⟩
  obtain ⟨f,hf,hb',hf'⟩ := D.avoid k hu hb
  refine ⟨f,fun t ↦ ⟨h (hf t).1,hb' t,?_⟩,hf'⟩
  obtain ⟨v,hv,heq⟩ := (hf t).2
  exact heq ▸ D.twins hd hv

theorem ExchangeSystem.retain_finite (h : ExchangeSystem k S)
    (hb : B.Finite) (hp : B ⊆ S) (he : Exchangeable B A) (ha : A.Finite) : A ⊆ S := by
  intro a h₁
  by_contra h₂
  obtain ⟨b,_,hn,ht⟩ := h.fresh a h₂ _ (hb.union ha)
  exact hn (.inr (he _ h₁ (fun h' ↦ h₂ (hp h')) b (fun h' ↦ hn (.inl h')) ht))

theorem ExchangeSystem.retain_infinite (h : ExchangeSystem k S)
    (hs : S ⊆ {a | count k a = 0}) (hb : B.Finite) (he : Exchangeable B A) (ha : A.Infinite) :
    Nonempty (↥(A ∩ S) ≃ k) := by
  obtain ⟨C,hc,hg⟩ := h.many
  obtain ⟨x,hx,hn⟩ := (ha.diff (hb.union hc)).nonempty
  obtain ⟨f,hf,hf'⟩ := hg x (fun hx' ↦ hn (.inr hx')) B hb
  apply card_of_parameters f _ hf' (fun _ hh ↦ hs hh.2)
  exact fun t ↦ ⟨he _ hx (fun h' ↦ hn (.inl h')) _ (hf t).2.1 (hf t).2.2,(hf t).1⟩

theorem Diagram.retain_finite (hd : 0 < d) (h : D.split k ⊆ S)
    (hb : B.Finite) (hp : B ⊆ S) (he : Exchangeable B A) (ha : A.Finite) : A ⊆ S :=
  (D.exchange hd h).retain_finite hb hp he ha

theorem Diagram.retain_infinite (hd : 0 < d) (h : D.split k ⊆ S)
    (hs : S ⊆ {a | count k a = 0}) (hb : B.Finite) (he : Exchangeable B A) (ha : A.Infinite) :
    Nonempty (↥(A ∩ S) ≃ k) :=
  (D.exchange hd h).retain_infinite hs hb he ha

end FiniteHilbert.BinaryForms
