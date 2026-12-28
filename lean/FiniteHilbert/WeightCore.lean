import FiniteHilbert.WeightPairs

/-!
# The set of letters paired at a given midpoint

A quadratic weight with two representations pairs at least three
distinct letters. All but one letter then determine the last one.
-/
noncomputable section
namespace FiniteHilbert.Terminal.Quadrics

variable {S : Set ℂ} {t s : ℂ}

def core (S : Set ℂ) (t : ℂ) := {x ∈ S | 2*t-x ∈ S}

theorem core_le (S : Set ℂ) (t : ℂ) : core S t ⊆ S := fun _ h ↦ h.1

theorem core_reflect (x : ℂ) (hx : x ∈ core S t) : 2*t-x ∈ core S t :=
  ⟨hx.2,by rw [show 2*t-(2*t-x)=x by ring]; exact hx.1⟩

theorem triple_bound (hf : S.Finite) {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) : 3 ≤ S.ncard := by
  have he : ({z,y,x} : Set ℂ) ⊆ S := by
    simp [Set.insert_subset_iff,hx,hy,hz]
  have hi := Set.ncard_le_ncard he hf
  rwa [Set.ncard_insert_of_notMem (by simp [hxz,hyz]),Set.ncard_pair hxy] at hi

theorem core_three (hf : S.Finite) (hh : TwoSums S t) : 3 ≤ (core S t).ncard := by
  obtain ⟨x,y,hx,hx',hy,hy',he,he'⟩ := hh
  have hu := hf.subset (core_le S t)
  have h₁ : x ∈ core S t := ⟨hx,hx'⟩
  have h₂ : y ∈ core S t := ⟨hy,hy'⟩
  by_cases h : 2*t-x = x
  · refine triple_bound hu h₁ h₂ (core_reflect y h₂) he ?_ ?_
    · intro e
      exact he' (by linear_combination -e)
    intro e
    exact he (by linear_combination (h-e)/2)
  exact triple_bound hu h₁ h₂ (core_reflect x h₁) he h he'.symm

theorem core_last (hc : 3 ≤ (core S t).ncard) {x : ℂ} (hx : x ∈ core S t)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ y ∈ core S t, y ≠ x → σ y = y) : σ x = x := by
  have hz : ¬ core S t ⊆ {x,2*t-x} := by
    intro h
    have hi := Set.ncard_le_ncard h
    have hs := Set.ncard_insert_le x {2*t-x}
    rw [Set.ncard_singleton] at hs
    omega
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hy'
  have he := hσ _ (core_reflect y hy) (by
    intro e
    exact hy'.2 (by linear_combination -e))
  rw [map_sub,map_mul,map_ofNat,hσ y hy hy'.1] at he
  have ht : σ t = t := by linear_combination he/2
  by_cases he' : 2*t-x = x
  · rwa [show x=t by linear_combination -he'/2]
  have hs := hσ _ (core_reflect x hx) he'
  rw [map_sub,map_mul,map_ofNat,ht] at hs
  exact sub_right_inj.mp hs

theorem core_seed (hf : S.Finite) (hh : TwoSums S t) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard+1 = S.ncard ∧ Determines S Z := by
  have hc := core_three hf hh
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (core S t).ncard ≠ 0)
  refine ⟨S \ {x},hf.diff,?_,?_⟩
  · rw [Set.ncard_diff_singleton_of_mem hx.1]
    have := Set.ncard_le_ncard (core_le S t) hf
    omega
  intro σ hσ y hy
  by_cases he : y = x
  · subst y
    exact core_last hc hx σ (fun z hz hn ↦ hσ z ⟨hz.1,hn⟩)
  exact hσ _ ⟨hy,he⟩

theorem two_seeds (hf : S.Finite) (hn : S.ncard ≤ 4)
    (ht : TwoSums S t) (hs : TwoSums S s) (hne : s ≠ t) (hp : core S t ≠ S) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ 2 ∧ Determines S Z := by
  have hc := core_three hf ht
  have hd := core_three hf hs
  have hv := hf.subset (core_le S t)
  have hw : (core S t).ncard < S.ncard := lt_of_not_ge fun h ↦ hp
    (Set.eq_of_subset_of_ncard_le (core_le S t) h hf)
  have hi : (S \ core S t).ncard ≤ 1 := by
    have := Set.ncard_diff_add_ncard_of_subset (core_le S t) hf
    omega
  have hu := (Set.ncard_le_one hf.diff).mp hi
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (core S t).ncard ≠ 0)
  have hm : ¬ core S s ⊆ core S t := by
    intro he
    have he' := Set.eq_of_subset_of_ncard_le he (by omega) hv
    apply hne
    apply mirror_unique hv ⟨x,hx⟩ _ core_reflect
    rw [← he']
    exact core_reflect
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hm
  refine ⟨core S t \ {x},hv.diff,?_,?_⟩
  · rw [Set.ncard_diff_singleton_of_mem hx]
    omega
  intro σ hσ
  have he : ∀ z ∈ core S t, σ z = z := by
    intro z hz
    by_cases e : z = x
    · subst z
      exact core_last hc hx σ (fun w hh hn ↦ hσ w ⟨hh,hn⟩)
    exact hσ z ⟨hz,e⟩
  have hyσ : σ y = y := core_last hd hy σ (by
    intro w hh hw
    exact he w (by_contra fun h ↦ hw (hu _ ⟨hh.1,h⟩ _ ⟨hy.1,hy'⟩)))
  intro z hz
  by_cases e : z ∈ core S t
  · exact he z e
  rwa [hu z ⟨hz,e⟩ y ⟨hy.1,hy'⟩]

theorem two_core_cost (hf : S.Finite) (hn : S.ncard ≤ 4)
    (ht : TwoSums S t) (hs : TwoSums S s) (hne : s ≠ t) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ 2 ∧ Determines S Z := by
  by_cases h : core S t = S
  · apply two_seeds hf hn hs ht hne.symm
    intro e
    obtain ⟨x,_,hx,_⟩ := ht
    apply hne
    refine mirror_unique hf ⟨x,hx⟩ ?_ ?_
    · exact fun x hx ↦ (show x ∈ core S s from e.symm ▸ hx).2
    exact fun x hx ↦ (show x ∈ core S t from h.symm ▸ hx).2
  exact two_seeds hf hn ht hs hne h

end FiniteHilbert.Terminal.Quadrics
