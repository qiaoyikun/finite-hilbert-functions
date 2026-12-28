import FiniteHilbert.RankTableCorrectness
import FiniteHilbert.RankTableAvailability

/-! Fix the bijection by prescribing the meaning of every key on the ambient class space. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {A : Type*} [PartialOrder A] {S : Set A} {g : Table} {R : Key → A → Prop}

def NamedTable (S : Set A) (g : Table) (R : Key → A → Prop) : Prop :=
  ∃ D : TableModel (↥S) g, ∀ v k, R k (D.iso v).val ↔ D.rows.name v = k

theorem named_by {P : Type} [PartialOrder P] [Finite P] (D : Listing P)
    (e : P ≃o S) (hg : D.table = g) (hr : ∀ v k, R k (e v).val ↔ D.name v = k) :
    NamedTable S g R :=
  ⟨⟨P,D,e,hg⟩,hr⟩

theorem named_empty (R : Key → A → Prop) : NamedTable ∅ [] R := by
  obtain ⟨D⟩ := empty_listed (A := ↥(∅ : Set A))
  exact ⟨D,fun v ↦ isEmptyElim (D.iso v)⟩

def NamedCorrect (S : Set A) (g : Table) (R : Key → A → Prop) : Prop :=
  ∃ f : S → Key, Function.Injective f ∧
    (∀ x : S, ∀ k, R k x.val ↔ f x = k) ∧
    (∀ k, k ∈ keys g ↔ ∃ x, f x = k) ∧
    (∀ x y : S, edge g (f x) (f y) ↔ Arrow x.val y.val) ∧
    ∀ x y : S, Calculator.path g (f x) (f y) ↔ y.val ≤ x.val

theorem NamedTable.correct (h : NamedTable S g R)
    (hc : ∀ x y : S, Arrow x.val y.val ↔ Arrow x y) : NamedCorrect S g R := by
  obtain ⟨D,hD⟩ := h
  let f : S → Key := D.rows.name ∘ D.iso.symm
  rw [← D.table]
  refine ⟨f,D.rows.unique.comp D.iso.symm.injective,?_,?_,?_,?_⟩
  · intro x k
    simpa only [OrderIso.apply_symm_apply] using hD (D.iso.symm x) k
  · intro k
    rw [D.rows.mem_keys]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨D.iso v,by simp [f]⟩
    exact fun ⟨x,hx⟩ ↦ ⟨D.iso.symm x,hx⟩
  · intro x y
    rw [hc]
    exact (D.rows.arrow_iff (D.iso.symm x) (D.iso.symm y)).trans
      (apply_covBy_apply_iff D.iso.symm)
  exact fun x y ↦ (D.rows.path_iff (D.iso.symm x) (D.iso.symm y)).trans D.iso.symm.le_iff_le

theorem NamedCorrect.lookup (h : NamedCorrect S g R) (k : Key) :
    k ∈ keys g ↔ ∃! x : S, R k x.val := by
  obtain ⟨f,hi,hr,hk,_⟩ := h
  rw [hk]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(hr _ _).mpr rfl,fun y hy ↦ hi ((hr _ _).mp hy)⟩
  exact fun ⟨x,hx,_⟩ ↦ ⟨x,(hr _ _).mp hx⟩

theorem NamedCorrect.compare (h : NamedCorrect S g R) {u v : Key} {x y : S}
    (hx : R u x.val) (hy : R v y.val) :
    (edge g u v ↔ Arrow x.val y.val) ∧ (Calculator.path g u v ↔ y.val ≤ x.val) := by
  obtain ⟨f,_,hr,_,he,hp⟩ := h
  rw [← (hr x u).mp hx,← (hr y v).mp hy]
  exact ⟨he x y,hp x y⟩

end FiniteHilbert.Segre.Kronecker
