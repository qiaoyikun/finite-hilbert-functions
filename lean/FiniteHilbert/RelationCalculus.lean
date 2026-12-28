import FiniteHilbert.ClassRelations

/-!
# Boolean operations, composition and projection for class relations
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H K L : HF} {R S : Classes H → Classes K → Prop}

theorem ConstructibleRel.pull (h : ConstructibleRel R) {ι : Type}
    (f : (ι → ℂ) → Table H) (g : (ι → ℂ) → Table K)
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hg : ∀ i, PolyOn id (fun z ↦ g z i)) :
    ConstructibleSet {z | g z ∈ pairLaws R (f z)} := by
  exact ConstructibleSet.preimage h (f := fun z ↦ Sum.elim (f z) (g z))
    (by rintro (i|j); exact hf i; exact hg j)

theorem ConstructibleRel.flip (h : ConstructibleRel R) :
    ConstructibleRel (fun y x ↦ R x y) := by
  apply of_affine (P := fun y x ↦ y ∈ pairLaws R x)
  · exact h.pull (fun z ↦ z ∘ Sum.inr) (fun z ↦ z ∘ Sum.inl)
      (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  exact fun a b ↦ pair_iff R (encodes_law b) (encodes_law a)

theorem ConstructibleRel.diff (h : ConstructibleRel R) (k : ConstructibleRel S) :
    ConstructibleRel (fun x y ↦ R x y ∧ ¬ S x y) := by
  apply of_affine (P := fun x y ↦ y ∈ pairLaws R x ∧ y ∉ pairLaws S x)
    (ConstructibleSet.diff h k)
  exact fun a b ↦ and_congr (pair_iff R (encodes_law a) (encodes_law b))
    (not_congr (pair_iff S (encodes_law a) (encodes_law b)))

theorem ConstructibleRel.inter (h : ConstructibleRel R) (k : ConstructibleRel S) :
    ConstructibleRel (fun x y ↦ R x y ∧ S x y) := by
  apply of_affine (P := fun x y ↦ y ∈ pairLaws R x ∧ y ∈ pairLaws S x)
    (ConstructibleSet.inter h k)
  exact fun a b ↦ and_congr (pair_iff R (encodes_law a) (encodes_law b))
    (pair_iff S (encodes_law a) (encodes_law b))

theorem ConstructibleRel.comp {Q : Classes K → Classes L → Prop}
    (h : ConstructibleRel R) (k : ConstructibleRel Q) :
    ConstructibleRel (fun x z ↦ ∃ y, R x y ∧ Q y z) := by
  let A := (Tensor H ⊕ Tensor L) ⊕ Tensor K
  let x (z : A → ℂ) (i : Tensor H) := z (.inl (.inl i))
  let y (z : A → ℂ) (i : Tensor K) := z (.inr i)
  let u (z : A → ℂ) (i : Tensor L) := z (.inl (.inr i))
  have h1 := h.pull x y (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have h2 := k.pull y u (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleRel
  convert (h1.inter h2).project using 1
  ext z
  constructor
  · rintro ⟨a,c,ha,hc,b,hab,hbc⟩
    exact ⟨_,⟨a,b,ha,encodes_rep b,hab⟩,b,c,encodes_rep b,hc,hbc⟩
  rintro ⟨_,⟨a,b,ha,hb,hab⟩,c,d,hc,hd,hcd⟩
  obtain rfl := hb.unique hc
  exact ⟨a,d,ha,hd,b,hab,hcd⟩

theorem ConstructibleRel.section_right (h : ConstructibleRel R) (a : Classes H) :
    Constructible {b | R a b} := by
  let f (_ : Table K) := lawCoordinates (rep a).val
  unfold Constructible
  convert h.pull f id (fun _ ↦ PolyOn.const id _) (fun _ ↦ PolyOn.coord id _) using 1
  ext x
  rw [tables_iff]
  exact ⟨fun ⟨b,hab,hb⟩ ↦ ⟨a,b,encodes_rep a,hb,hab⟩,
    fun ⟨_,b,ha,hb,hab⟩ ↦ ⟨b,ha.unique (encodes_rep a) ▸ hab,hb⟩⟩

theorem ConstructibleRel.preimage (h : ConstructibleRel R) {U : Set (Classes K)}
    (k : Constructible U) : Constructible {a | ∃ b ∈ U, R a b} := by
  have hU := ConstructibleSet.preimage k (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inr)
    (fun _ ↦ PolyOn.coord id _)
  unfold Constructible
  convert (ConstructibleSet.inter h hU).project using 1
  ext x
  rw [tables_iff]
  constructor
  · rintro ⟨a,⟨b,hb,hab⟩,ha⟩
    exact ⟨_,⟨a,b,ha,encodes_rep b,hab⟩,((encodes_rep b).mem_iff U).mpr hb⟩
  rintro ⟨_,⟨a,b,ha,hb,hab⟩,hU⟩
  exact ⟨a,⟨b,(hb.mem_iff U).mp hU,hab⟩,ha⟩

end FiniteHilbert.Moduli
