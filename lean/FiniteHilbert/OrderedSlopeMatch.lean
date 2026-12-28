import FiniteHilbert.SlopeDegree
import FiniteHilbert.RootMatchTest

/-! Ordered projective matches for a prescribed parameter and a rationality criterion. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}

def Gives (u : Vec 4) (t : Parameter) := ∃ h : Function.Injective u, simple h = generic t

theorem gives_some (hu : Function.Injective u) : ∃ t, Gives u t := by
  obtain ⟨t,h⟩ := parameter_of_roots hu
  exact ⟨t,hu,(generic_eq hu t).mpr h⟩

theorem Gives.matching (h : Gives u t) (hx : x ∈ fiber t) :
    ∃ π : Equiv.Perm (Fin 4), slopes x ∘ π ∈ images u := by
  obtain ⟨hu,he⟩ := h
  obtain ⟨hg,hx⟩ := mem_fiber.mp hx
  exact roots_of_match hu
    (((simple_represents hu).eq_iff (simple_represents (good_iff.mp hg))).mp (he.trans hx.symm))

theorem Gives.member (h : Gives u t) (hx : Good x)
    (hm : ∃ π : Equiv.Perm (Fin 4), slopes x ∘ π ∈ images u) : x ∈ fiber t := by
  obtain ⟨hu,he⟩ := h
  have hh := ((simple_represents hu).eq_iff (simple_represents (good_iff.mp hx))).mpr
    (match_of_roots hm)
  exact mem_fiber.mpr ⟨hx,hh.symm.trans he⟩

theorem images_twist (σ : ℂ ≃+* ℂ) (π : Equiv.Perm (Fin 4))
    (h : slopes x ∘ π ∈ images u) : slopes (σ x) ∘ π ∈ images (σ ∘ u) := by
  have he : σ ∘ slopes x = slopes (σ x) := by
    funext i
    fin_cases i <;> simp [slopes,map_ofNat]
  rw [← he]
  exact ((images.test h).mobius).lift σ.toRingHom

theorem perm_of_subset {n : ℕ} {v w : Vec n} (hw : Function.Injective w)
    (h : Set.range w ⊆ Set.range v) : ∃ π : Equiv.Perm (Fin n), v ∘ π = w := by
  choose f hf using fun i ↦ h (Set.mem_range_self i)
  have hi : Function.Injective f := by
    intro i j he
    apply hw
    rw [← hf i,← hf j,he]
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,funext hf⟩

theorem Gives.of_subset (h : Gives u t) (hv : Function.Injective v)
    (hs : Set.range v ⊆ Set.range u) : Gives v t := by
  obtain ⟨hu,he⟩ := h
  obtain ⟨π,hπ⟩ := perm_of_subset hv hs
  refine ⟨hv,Eq.trans ?_ he⟩
  apply ((simple_represents hv).eq_iff (simple_represents hu)).mpr
  exact match_of_roots ⟨π,by rw [hπ]; exact images.refl v⟩

theorem Gives.stable_fiber (h : Gives u t) (hs : StableScalars k (Set.range u)) :
    StableScalars k (fiber t) := by
  intro x hx σ hσ
  obtain ⟨π,hπ⟩ := h.matching hx
  have hu := h.choose
  have he : Gives (σ ∘ u) t := h.of_subset (σ.injective.comp hu) (by
    rintro _ ⟨i,rfl⟩
    exact hs (Set.mem_range_self i) hσ)
  obtain ⟨hg,_⟩ := mem_fiber.mp hx
  have hm : Good (σ x) := by
    have e₂ : σ 2 = 2 := map_ofNat _ _
    exact ⟨by simpa using σ.injective.ne hg.1,by simpa using σ.injective.ne hg.2.1,
      e₂ ▸ σ.injective.ne hg.2.2⟩
  exact he.member hm ⟨π,images_twist σ π hπ⟩

theorem Gives.rational (h : Gives u t) (hs : StableScalars k (Set.range u)) :
    t.val.getD 0 ∈ k := by
  obtain ⟨x,hx⟩ := fiber_nonempty t
  rw [← fixed_iff_mem]
  intro σ hσ
  have he : label (σ x) = t.val := h.stable_fiber hs hx hσ
  rw [label_action,show label x = t.val from hx] at he
  cases e : t.val with
  | none => exact map_zero σ
  | some r =>
    rw [e] at he
    exact Option.some.inj he

end FiniteHilbert.Segre.Four.Chart
