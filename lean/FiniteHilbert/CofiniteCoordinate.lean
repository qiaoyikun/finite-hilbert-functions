import FiniteHilbert.CodeGraph

/-!
# A cofinite coordinate on any infinite constructible family of classes
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli Cardinal
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {H : HF} {S : Set (Classes H)}

theorem cofinite_coordinate {U : Set (ι → ℂ)} (hu : ConstructibleSet U) (hi : U.Infinite) :
    ∃ i : ι, ((fun x ↦ x i) '' U)ᶜ.Finite := by
  have hm : ∃ i : ι, ((fun x ↦ x i) '' U).Infinite := by
    by_contra! he
    apply hi
    have hf (i : ι) : ((fun x ↦ x i) '' U).Finite := not_not.mp (he i)
    exact (Set.Finite.pi' hf).subset fun x hx i ↦ ⟨x,hx,rfl⟩
  obtain ⟨i,h⟩ := hm
  let f (x : ι → ℂ) : Empty ⊕ Unit → ℂ := fun _ ↦ x i
  have hc := hu.image (f := f) (fun _ ↦ PolyOn.coord id _)
  let t : Empty → ℂ := Empty.elim
  have he : lineFiber (f '' U) t = (fun x ↦ x i) '' U := by
    ext z
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,congrFun e (.inr ())⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,by funext j; cases j with
      | inl j => exact j.elim
      | inr j => rfl⟩
  have ht := fiber_dichotomy hc t
  rw [he] at ht
  exact ⟨i,ht.resolve_left h⟩

theorem cofinite_code (hs : Constructible S) (hi : S.Infinite) :
    ∃ i : Box (radicalDim H), ((fun a ↦ code a i) '' S)ᶜ.Finite := by
  obtain ⟨i,he⟩ := cofinite_coordinate (code_constructible_iff.mpr hs)
    (hi.image code_injective.injOn)
  rw [Set.image_image] at he
  exact ⟨i,he⟩


/-- Removing a finite exceptional set still leaves continuum many
values outside any proper subfield, even an uncountable one. -/
theorem many_outside {L : Subfield ℂ} (hl : L ≠ ⊤) {T : Set ℂ} (ht : T.Finite) :
    #ℂ ≤ #↥((L : Set ℂ)ᶜ \ T) := by
  have hn : ∃ z : ℂ, z ∉ L := by
    by_contra! he
    exact hl (top_le_iff.mp (fun z _ ↦ he z))
  obtain ⟨z,hz⟩ := hn
  obtain ⟨e⟩ := complement_equiv hz
  letI := e.infinite_iff.mp inferInstance
  have hi := Set.infinite_coe_iff.mp (inferInstance : Infinite ↥((L : Set ℂ)ᶜ))
  letI := Set.infinite_coe_iff.mpr (hi.diff ht)
  have hm := aleph0_le_mk ↥((L : Set ℂ)ᶜ \ T)
  exact (mk_congr e).le.trans ((le_mk_diff_add_mk _ _).trans_eq
    (add_eq_left hm (ht.countable.le_aleph0.trans hm)))

theorem many_off_field {L : Subfield ℂ} (hl : L ≠ ⊤) (hs : Constructible S)
    (hi : S.Infinite) {P : Classes H → Prop}
    (h : ∀ a ∈ S, (∃ i, code a i ∉ L) → P a) :
    Nonempty (↥{a ∈ S | P a} ≃ ℂ) := by
  obtain ⟨i,hf⟩ := cofinite_code hs hi
  let U := ((L : Set ℂ)ᶜ \ ((fun a ↦ code a i) '' S)ᶜ)
  have he (u : U) : ∃ a ∈ S, code a i = u.val := not_not.mp u.property.2
  choose g hg hge using he
  let f : U → {a ∈ S | P a} := fun u ↦ ⟨g u,hg u,h _ (hg u)
    ⟨i,by rw [hge]; exact u.property.1⟩⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have e : g u = g v := congrArg Subtype.val huv
    exact Subtype.ext ((hge u).symm.trans ((congrArg (fun a ↦ code a i) e).trans (hge v)))
  exact continuum_of_finite_fibres (f := f) (fun a ↦ (Set.finite_singleton a).preimage hinj.injOn)
    (many_outside hl hf) ((mk_set_le _).trans (classes_le_complex H))

theorem distinct_twists (hs : Constructible S) (hi : S.Infinite) {σ τ : ℂ ≃+* ℂ}
    (hσ : σ ≠ τ) :
    Nonempty (↥{a ∈ S | twistOrder σ H a ≠ twistOrder τ H a} ≃ ℂ) := by
  let L := σ.toRingHom.eqLocusField τ.toRingHom
  have hl : L ≠ ⊤ := by
    intro he
    apply hσ
    apply RingEquiv.ext
    intro z
    exact (show z ∈ L from he.symm ▸ Subfield.mem_top z)
  apply many_off_field hl hs hi
  rintro a _ ⟨i,h⟩ ha
  have e := congrArg code ha
  rw [code_twist,code_twist] at e
  exact h (congrFun e i)

theorem moved_continuum (hs : Constructible S) (hi : S.Infinite) {σ : ℂ ≃+* ℂ}
    (hσ : σ ≠ RingEquiv.refl ℂ) :
    Nonempty (↥{a ∈ S | twistOrder σ H a ≠ a} ≃ ℂ) := by
  have he (a : Classes H) : twistOrder (RingEquiv.refl ℂ) H a = a :=
    (code_fixed _ a).mpr fun _ _ ↦ rfl
  simpa only [he] using distinct_twists hs hi hσ

theorem twist_injective (H : HF) [Infinite (Classes H)] :
    Function.Injective (fun σ ↦ twistOrder σ H) := by
  intro σ τ he
  by_contra hn
  obtain ⟨e⟩ := distinct_twists (constructible_classes H) Set.infinite_univ hn
  exact (e.symm 0).property.2 (DFunLike.congr_fun he _)

end FiniteHilbert.Parameters
