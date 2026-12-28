import FiniteHilbert.NamedRankQuery

/-! Finite rank orders of equal cardinality admit a unique key-preserving isomorphism. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {A B : Type*} [PartialOrder A] [PartialOrder B] {S : Set A} {T : Set B}
variable {g : Table} {R : Key → A → Prop} {Q : Key → B → Prop}

theorem NamedCorrect.unique_iso (h : NamedCorrect S g R) (h' : NamedCorrect T g Q) :
    ∃! e : S ≃o T, ∀ x : S, ∀ k, R k x.val ↔ Q k (e x).val := by
  obtain ⟨f,hi,hR,hf,_,hp⟩ := h
  obtain ⟨j,hj,hQ,hj',_,hq⟩ := h'
  choose e he using fun x ↦ (hj' (f x)).mp ((hf _).mpr ⟨x,rfl⟩)
  have hb : Function.Bijective e := by
    constructor
    · intro x y hxy
      exact hi ((he x).symm.trans ((congrArg j hxy).trans (he y)))
    intro y
    obtain ⟨x,hx⟩ := (hf (j y)).mp ((hj' _).mpr ⟨y,rfl⟩)
    exact ⟨x,hj ((he x).trans hx)⟩
  have ho (x y : S) : e x ≤ e y ↔ x ≤ y := by
    change (e x).val ≤ (e y).val ↔ x.val ≤ y.val
    rw [← hq,he,he,hp]
  let E : S ≃o T := ⟨Equiv.ofBijective e hb,fun {_ _} ↦ ho _ _⟩
  have hn (x : S) (k : Key) : R k x.val ↔ Q k (E x).val := by
    rw [hR,hQ,show j (E x) = f x from he x]
  refine ⟨E,hn,?_⟩
  intro F hF
  apply DFunLike.ext
  intro x
  exact hj ((hQ _ _).mp ((hF x (j (E x))).mp ((hn x _).mpr ((hQ _ _).mpr rfl))))

variable {n b n' b' : ℕ} {a a' : Option ℕ}

theorem rankQuery_by_card (h : (rankFamily n b a).Finite) :
    (rankQuery n b a).graph = some (rankTable (rankFamily n b a).ncard) := by
  have hs := rankQuery_spec n b a
  have hg := (rankQuery_graph_iff n b a).mpr h
  cases he : rankQuery n b a with
  | empty =>
    rw [he] at hs
    change rankFamily n b a = ∅ at hs
    rw [hs,Set.ncard_empty]
    rfl
  | finite w =>
    rw [he] at hs
    rw [hs.2.2.1]
    rfl
  | continuum t => rw [he] at hg; contradiction

theorem rankFamily_card_le (h : (rankFamily n b a).Finite) :
    (rankFamily n b a).ncard ≤ 7 := by
  have hs := congrArg Prod.fst (rankQuery_correct (rankQuery_by_card h)).2.2.1
  change (rankTable (rankFamily n b a).ncard).length = (rankFamily n b a).ncard at hs
  generalize (rankFamily n b a).ncard = w at hs ⊢
  unfold rankTable at hs
  split at hs <;> first | omega | (rw [List.length_nil] at hs; omega)

theorem rankFamily_unique_iso (h : (rankFamily n b a).Finite)
    (h' : (rankFamily n' b' a').Finite)
    (hc : (rankFamily n b a).ncard = (rankFamily n' b' a').ncard) :
    ∃! e : rankFamily n b a ≃o rankFamily n' b' a', ∀ x : rankFamily n b a, ∀ k,
      rankMeaning n b a k x.val ↔ rankMeaning n' b' a' k (e x).val := by
  have hg := rankQuery_by_card h
  rw [hc] at hg
  exact (rankQuery_certificate hg).2.unique_iso (rankQuery_certificate (rankQuery_by_card h')).2

theorem rankFamily_iso_iff (h : (rankFamily n b a).Finite)
    (h' : (rankFamily n' b' a').Finite) :
    Nonempty (rankFamily n b a ≃o rankFamily n' b' a') ↔
    (rankFamily n b a).ncard = (rankFamily n' b' a').ncard := by
  constructor
  · rintro ⟨e⟩
    simpa only [Set.Nat.card_coe_set_eq] using Nat.card_congr e.toEquiv
  intro hc
  obtain ⟨e,_⟩ := rankFamily_unique_iso h h' hc
  exact ⟨e⟩

end FiniteHilbert.Segre.Kronecker
