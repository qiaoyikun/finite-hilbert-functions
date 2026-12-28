import FiniteHilbert.WordObstruction

/-! Free coordinates on the derivation space of an arbitrary monomial table. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial.Table
open OrbitParam

variable {n e d : ℕ} {β : Law d} (T : Table n e β)

abbrev blocked (p : Fin n × Fin d) : Prop := obstructs T.diagram p.1 (T.label p.2)

def Permitted (a : Fin n × Fin d → ℂ) : Prop := ∀ p, T.blocked p → a p = 0

theorem images_permitted (D : lawDerivations β) : T.Permitted (T.images D) :=
  fun _ h ↦ T.forced h D

def desc (a : Fin n × Fin d → ℂ) : Endom d :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (fun j ↦ T.differentiate a (T.label j))

theorem desc_label (a : Fin n × Fin d → ℂ) (j : Fin d) :
    T.desc a (basisVector j) = T.differentiate a (T.label j) := by
  rw [SymSq.bv]
  exact Basis.constr_basis _ _ _ _

variable {a : Fin n × Fin d → ℂ}

theorem desc_word (ha : T.Permitted a) (w : Word n) (hw : w ≠ 0) :
    T.desc a (T.mark w) = T.differentiate a w := by
  by_cases h : w ∈ T.diagram
  · obtain ⟨j,rfl⟩ := ((T.mem_diagram _).mp h).resolve_left hw
    rw [T.mark_label,T.desc_label]
  rw [T.omitted h,map_zero,differentiate]
  symm
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : T.blocked p
  · rw [ha _ hp,zero_smul]
  rw [T.allowed_zero hp h,smul_zero]

theorem desc_mem (ha : T.Permitted a) : T.desc a ∈ lawDerivations β := by
  apply LinearMap.mem_ker.mpr
  apply SymSq.product_ext
  intro i j
  rw [leibniz_apply,← T.mark_label i,← T.mark_label j,
    ← T.mark_mul _ _ (T.ne_zero i) (T.ne_zero j),
    T.desc_word ha _ (fun eq ↦ T.ne_zero i (add_eq_zero.mp eq).1),
    T.differentiate_product a (T.ne_zero i) (T.ne_zero j),
    T.desc_word ha _ (T.ne_zero i),T.desc_word ha _ (T.ne_zero j),sub_sub,sub_self]
  rfl

theorem exists_iff : (∃ D, T.images D = a) ↔ T.Permitted a := by
  constructor
  · rintro ⟨D,rfl⟩
    exact T.images_permitted D
  intro ha
  refine ⟨⟨T.desc a,T.desc_mem ha⟩,?_⟩
  funext p
  change T.desc a (T.mark {p.1}) p.2 = a p
  rw [T.desc_word ha _ (Multiset.singleton_ne_zero _),T.differentiate_letter]

def freeCoordinates : lawDerivations β ≃ₗ[ℂ] ({p // ¬ T.blocked p} → ℂ) := by
  let L : lawDerivations β →ₗ[ℂ] ({p // ¬ T.blocked p} → ℂ) := {
    toFun := fun D p ↦ T.images D p.val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro D E h
    apply T.images_injective
    funext p
    by_cases hp : T.blocked p
    · rw [T.images_permitted D _ hp,T.images_permitted E _ hp]
    exact congrFun h ⟨p,hp⟩
  intro b
  let a : Fin n × Fin d → ℂ := fun p ↦ if h : ¬ T.blocked p then b ⟨p,h⟩ else 0
  have ha : T.Permitted a := fun p h ↦ dif_neg (not_not.mpr h)
  obtain ⟨D,hD⟩ := T.exists_iff.mpr ha
  refine ⟨D,funext fun p ↦ ?_⟩
  change T.images D p.val = b p
  rw [hD]
  exact dif_pos p.property

end FiniteHilbert.Monomial.Table
