import FiniteHilbert.FreshDepth

/-!
# Counting a fixed dimension up to quantifier depth
-/
noncomputable section
open HilbertModality FirstOrder FirstOrder.Language FiniteHilbert.BinaryForms
namespace FiniteHilbert.Diagrams

variable {H : HF} {α : Type*} {n q : ℕ} {S : Set (Classes H)}

def Tests (S : Set (Classes H)) (q : ℕ) : Prop :=
  ∀ p : language.Sentence, depth p ≤ q → (p.Realize (Classes H) ↔ p.Realize (subdiagram S))

def atLeast (j n : ℕ) : language.Sentence :=
  BoundedFormula.exs (n := n) (
    BoundedFormula.iInf (fun i : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      (BoundedFormula.equal (.var (.inr i.val.1)) (.var (.inr i.val.2))).not) ⊓
    BoundedFormula.iInf (fun i : Fin n ↦
      Relations.boundedFormula₁ (L := language) (Symbol.dimension j) (.var (.inr i))))

theorem depth_atLeast (j n : ℕ) : depth (atLeast j n) = n := by
  rw [atLeast,depth_exs,depth_and,depth_iInf_zero _ (fun _ ↦ rfl),
    depth_iInf_zero _ (fun _ ↦ rfl),max_self,add_zero]

theorem realize_atLeast {M : Type*} [language.Structure M] {j : ℕ} :
    (atLeast j n).Realize M ↔ ∃ f : Fin n → M, Function.Injective f ∧
      ∀ i, Structure.RelMap (L := language) (Symbol.dimension j) ![f i] := by
  rw [atLeast,Sentence.Realize,BoundedFormula.realize_exs]
  refine exists_congr (fun f ↦ ?_)
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_iInf,BoundedFormula.realize_iInf]
  exact and_congr ⟨fun h i k hk ↦ by_contra fun hn ↦ h ⟨(i,k),hn⟩ hk,
    fun hi i h ↦ i.property (hi h)⟩ (forall_congr' fun _ ↦ BoundedFormula.realize_rel₁)

theorem Tests.levels (ht : Tests S q) (hn : n ≤ q) {j : ℕ}
    {f : Fin n → Classes H} (hi : Function.Injective f) (hd : ∀ i, orbitDimension (f i) = j) :
    ∃ g : Fin n → ↥S, Function.Injective g ∧ ∀ i, orbitDimension (g i).val = j := by
  have he := ht (atLeast j n) ((depth_atLeast _ _).trans_le hn)
  rw [realize_atLeast,realize_atLeast] at he
  exact he.mp ⟨f,hi,hd⟩

theorem Tests.three_levels (ht : Tests S q) (hf : S.Finite)
    {a b c i j k : ℕ} (hij : i < j) (hjk : j < k)
    {u : Fin a → Classes H} {v : Fin b → Classes H} {w : Fin c → Classes H}
    (ha : a ≤ q) (hu : Function.Injective u) (hi : ∀ x, orbitDimension (u x) = i)
    (hb : b ≤ q) (hv : Function.Injective v) (hj : ∀ x, orbitDimension (v x) = j)
    (hc : c ≤ q) (hw : Function.Injective w) (hk : ∀ x, orbitDimension (w x) = k) :
    a + b + c ≤ S.ncard := by
  obtain ⟨f,hi',he⟩ := ht.levels ha hu hi
  obtain ⟨g,hj',hg⟩ := ht.levels hb hv hj
  obtain ⟨l,hk',hl⟩ := ht.levels hc hw hk
  let D := fun x : ↥S ↦ orbitDimension x.val
  have hinj : Function.Injective (Sum.elim (Sum.elim f g) l) := by
    refine Sum.elim_injective.mpr ⟨Sum.elim_injective.mpr ⟨hi',hj',?_⟩,hk',?_⟩
    · exact fun x y h ↦ hij.ne ((he x).symm.trans ((congrArg D h).trans (hg y)))
    rintro (x|x) y h
    · exact (hij.trans hjk).ne ((he x).symm.trans ((congrArg D h).trans (hl y)))
    exact hjk.ne ((hg x).symm.trans ((congrArg D h).trans (hl y)))
  haveI := hf.to_subtype
  simpa only [Nat.card_sum,Nat.card_fin,Set.Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ hinj

end FiniteHilbert.Diagrams
