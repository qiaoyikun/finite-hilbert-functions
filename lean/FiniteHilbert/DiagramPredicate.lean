import FiniteHilbert.RelationFibres

/-!
# Testing predicates on polynomial families of tables

The test only needs to agree on tuples of valid tables. Quantifying
over a new class amounts to adding a new table, restricting that
table to the law locus and applying Chevalley's theorem.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ}

/-- A predicate is tested by a constructible set of parameters
on every polynomial tuple of radical tables. -/
def Testable (P : (Fin n → Classes H) → Prop) : Prop :=
  ∀ {I : Type} [Fintype I] (t : Fin n → (I → ℂ) → Table H),
    (∀ i j, PolyOn id (fun z ↦ t i z j)) →
    ∃ U : Set (I → ℂ), ConstructibleSet U ∧
      ∀ z x, (∀ i, Encodes (t i z) (x i)) → (z ∈ U ↔ P x)

variable {P Q : (Fin n → Classes H) → Prop}

theorem Testable.congr (hp : Testable P) (he : ∀ x, P x ↔ Q x) : Testable Q :=
  (show P = Q from funext fun x ↦ propext (he x)) ▸ hp

theorem Testable.binary {R : Classes H → Classes H → Prop}
    (hr : ConstructibleRel R) (i j : Fin n) :
    Testable (fun x ↦ R (x i) (x j)) := by
  intro I _ t ht
  exact ⟨_,hr.pull (t i) (t j) (ht i) (ht j),fun _ _ hx ↦ pair_iff _ (hx i) (hx j)⟩

theorem Testable.unary {S : Set (Classes H)} (hs : Constructible S) (i : Fin n) :
    Testable (fun x ↦ x i ∈ S) := by
  intro I _ t ht
  exact ⟨_,ConstructibleSet.preimage hs (f := t i) (ht i),fun _ _ hx ↦ (hx i).mem_iff S⟩

theorem Testable.imp (hp : Testable P) (hq : Testable Q) :
    Testable (fun x ↦ P x → Q x) := by
  intro I _ t ht
  obtain ⟨U,hu,he⟩ := hp t ht
  obtain ⟨V,hv,hf⟩ := hq t ht
  refine ⟨_,hu.compl.union hv,fun z x hx ↦ ?_⟩
  rw [Set.mem_union,Set.mem_compl_iff,he _ _ hx,hf _ _ hx]
  exact imp_iff_not_or.symm

private def extra {I : Type} (t : Fin n → (I → ℂ) → Table H) :
    Fin (n+1) → (I ⊕ Tensor H → ℂ) → Table H :=
  Fin.snoc (fun i z ↦ t i (z ∘ Sum.inl)) (fun z ↦ z ∘ Sum.inr)

private theorem extra_poly {I : Type} {t : Fin n → (I → ℂ) → Table H}
    (ht : ∀ i j, PolyOn id (fun z ↦ t i z j)) (i : Fin (n+1)) (j : Tensor H) :
    PolyOn id (fun z ↦ extra t i z j) := by
  induction i using Fin.lastCases with
  | last => simp only [extra,Fin.snoc_last]; exact PolyOn.coord id _
  | cast i =>
    simp only [extra,Fin.snoc_castSucc]
    obtain ⟨p,hp⟩ := ht i j
    exact (PolyOn.eval (y := fun z : I ⊕ Tensor H → ℂ ↦ z ∘ Sum.inl)
      (x := id) (fun _ ↦ PolyOn.coord id _) p).congr fun _ ↦ (hp _).symm

private theorem extra_encodes {I : Type} {t : Fin n → (I → ℂ) → Table H}
    {z : I → ℂ} {x : Fin n → Classes H} (hx : ∀ i, Encodes (t i z) (x i))
    {v : Table H} {a : Classes H} (hv : Encodes v a) (i : Fin (n+1)) :
    Encodes (extra t i (Sum.elim z v)) ((Fin.snoc x a : Fin (n+1) → Classes H) i) := by
  induction i using Fin.lastCases with
  | last => simp only [extra,Fin.snoc_last]; exact hv
  | cast i => simp only [extra,Fin.snoc_castSucc]; exact hx i

theorem Testable.all {P : (Fin (n+1) → Classes H) → Prop} (hp : Testable P) :
    Testable (fun x : Fin n → Classes H ↦ ∀ a, P (Fin.snoc x a)) := by
  intro I _ t ht
  obtain ⟨U,hu,he⟩ := hp (extra t) (extra_poly ht)
  have hX := (constructible_X H).preimage (f := fun z : I ⊕ Tensor H → ℂ ↦ z ∘ Sum.inr)
    (fun _ ↦ PolyOn.coord id _)
  refine ⟨_,(hX.diff hu).project.compl,fun z x hx ↦ ?_⟩
  constructor
  · intro h a
    apply (he (Sum.elim z (lawCoordinates (rep a).val)) _ (extra_encodes hx (encodes_rep a))).mp
    exact Classical.byContradiction fun hn ↦ h ⟨_,⟨_,(rep a).property,rfl⟩,hn⟩
  rintro h ⟨v,⟨b,hb,hv⟩,hn⟩
  change lawCoordinates b = v at hv
  subst v
  exact hn ((he _ _ (extra_encodes hx (encodes_law (H := H) ⟨b,hb⟩))).mpr (h _))


/-- Fixing all but one vertex gives a constructible subset of the quotient. -/
theorem Testable.last {P : (Fin (n+1) → Classes H) → Prop} (hp : Testable P)
    (x : Fin n → Classes H) : Constructible {a | P (Fin.snoc x a)} := by
  let t : Fin (n+1) → Table H → Table H :=
    Fin.snoc (fun i _ ↦ lawCoordinates (rep (x i)).val) id
  have ht (i : Fin (n+1)) (j : Tensor H) : PolyOn id (fun z ↦ t i z j) := by
    induction i using Fin.lastCases with
    | last => simp only [t,Fin.snoc_last]; exact PolyOn.coord id _
    | cast i => simp only [t,Fin.snoc_castSucc]; exact PolyOn.const id _
  obtain ⟨U,hu,he⟩ := hp t ht
  apply of_table_set (P := fun z ↦ z ∈ U) hu
  intro z a ha
  apply he z (Fin.snoc x a)
  intro i
  induction i using Fin.lastCases with
  | last => simp only [t,Fin.snoc_last]; exact ha
  | cast i => simp only [t,Fin.snoc_castSucc]; exact encodes_rep _

end FiniteHilbert.Diagrams
