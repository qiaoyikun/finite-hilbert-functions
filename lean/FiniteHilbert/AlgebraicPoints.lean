import FiniteHilbert.CofiniteCoordinate
import FiniteHilbert.BoundedDescent
import FiniteHilbert.FiniteCoefficients

/-!
# Algebraic points on any infinite constructible set stable over k

The upper bound counts tuples of algebraic numbers over k. For
the lower bound one coordinate takes all but finitely many values
of k. Each corresponding fibre contains an algebraic point.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} {S : Set (ι → ℂ)} {B : Set ℂ}

theorem zero_card_le (k : Subfield ℂ) (S : Set (ι → ℂ)) :
    #↥{x ∈ S | trSize k (Set.range x) = 0} ≤ #k := by
  let U := {x ∈ S | trSize k (Set.range x) = 0}
  let f : U → ι → {z : ℂ // IsAlgebraic k z} := fun x i ↦
    ⟨x.val i,(mem_algebraic_iff k).mp
      ((trSize_zero_iff k (Set.finite_range _)).mp x.property.2 (Set.mem_range_self i))⟩
  have hf : Function.Injective f := fun _ _ e ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun e i))
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι,Algebraic.cardinalMk_of_infinite]
  exact power_nat_le (aleph0_le_mk _)

theorem Stable.algebraic_fibre (h : Stable k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : ConstructibleSet S) (i : ι) {t : ℂ} (ht : t ∈ k)
    (he : t ∈ (fun x ↦ x i) '' S) :
    ∃ x ∈ S, trSize k (Set.range x) = 0 ∧ x i = t := by
  let T := S ∩ {x | x i = t}
  have hs : Stable k B T := by
    rintro σ hσ x ⟨hx,hxt⟩
    exact ⟨h σ hσ _ hx,(congrArg σ hxt).trans (hσ.1 t ht)⟩
  have hd : ConstructibleSet T := hc.inter (constructible_eq (PolyOn.coord id i) (PolyOn.const id t))
  obtain ⟨y,hy,ey⟩ := he
  obtain ⟨x,⟨hx,ex⟩,ha⟩ := hs.algebraic_point hd ⟨y,hy,ey⟩
  have hl : fieldOf k B ≤ fieldOf k ∅ := fieldOf_le hb
  exact ⟨x,hx,(trSize_zero_iff k (Set.finite_range x)).mpr (ha.trans hl),ex⟩

theorem Stable.zero_equiv (h : Stable k B S) (hb : B ⊆ fieldOf k ∅)
    (hc : ConstructibleSet S) (hi : S.Infinite) :
    Nonempty (↥{x ∈ S | trSize k (Set.range x) = 0} ≃ k) := by
  obtain ⟨i,ht⟩ := cofinite_coordinate hc hi
  let T := ((fun x ↦ x i) '' S)ᶜ
  let U := (k : Set ℂ) \ T
  have hi' : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  letI : Infinite U := Set.infinite_coe_iff.mpr (hi'.diff ht)
  have he (u : U) := h.algebraic_fibre hb hc i u.property.1 (not_not.mp u.property.2)
  choose f hf hz fe using he
  let g : U → {x ∈ S | trSize k (Set.range x) = 0} := fun u ↦ ⟨f u,hf u,hz u⟩
  have hg : Function.Injective g := by
    intro u v huv
    have e : f u = f v := congrArg Subtype.val huv
    exact Subtype.ext ((fe u).symm.trans ((congrFun e i).trans (fe v)))
  apply Cardinal.eq.mp
  have hu := aleph0_le_mk U
  refine le_antisymm (zero_card_le _ _) (le_trans ?_ (mk_le_of_injective hg))
  exact (le_mk_diff_add_mk (k : Set ℂ) T).trans_eq (add_eq_left hu (ht.countable.le_aleph0.trans hu))


theorem Stable.positive_equiv (h : Stable k ∅ S) {r : ℕ} (hr : 0 < r)
    (hn : ∃ x ∈ S, trSize k (Set.range x) = r) :
    Nonempty (↥{x ∈ S | trSize k (Set.range x) = r} ≃ ℂ) := by
  obtain ⟨x,hx,rfl⟩ := hn
  apply Cardinal.eq.mp
  refine le_antisymm ((mk_set_le _).trans ?_) (h.many hx hr)
  rw [mk_arrow,lift_id,lift_id,mk_fintype ι]
  exact power_nat_le (aleph0_le_mk _)

/-- An injective family of coordinates identifies parameter levels with
the corresponding point ranks in its image. -/
def rankEquiv {A : Type*} {c : A → ι → ℂ} {p : A → ℕ}
    (hi : Function.Injective c) (hp : ∀ x, trSize k (Set.range (c x)) = p x)
    (U : Set A) (r : ℕ) :
    ↥{x ∈ U | p x = r} ≃ ↥{y ∈ c '' U | trSize k (Set.range y) = r} := by
  apply Set.BijOn.equiv c
  refine ⟨fun x hx ↦ ⟨⟨x,hx.1,rfl⟩,(hp x).trans hx.2⟩,hi.injOn,?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,(hp x).symm.trans h⟩,rfl⟩


theorem positive_dimension_iff (hc : ConstructibleSet S) :
    natDim 1 ≤ affineDim S ↔ S.Infinite := by
  refine ⟨fun h hf ↦ ?_,fun hi ↦ ?_⟩
  · exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp (h.trans (affineDim_le_zero_of_finite hf)))
  obtain ⟨K,hK,hs⟩ := countable_base hc
  obtain ⟨i,ht⟩ := cofinite_coordinate hc hi
  obtain ⟨z,hz,h⟩ := (available_countable K (trSize K ∅ + 1)).avoid Set.finite_empty ht
  obtain ⟨x,hx,ex⟩ := not_not.mp hz
  have hp : 0 < trSize K (Set.range x) := by
    refine Nat.pos_of_ne_zero fun he ↦ h ?_
    exact (trSize_zero_iff K (Set.finite_range _)).mp he ⟨i,ex⟩
  exact (natDim_le_natDim.mpr hp).trans (hs.point_bound hc hx)

end FiniteHilbert.Parameters
