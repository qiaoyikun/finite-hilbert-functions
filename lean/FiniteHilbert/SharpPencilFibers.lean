import FiniteHilbert.CompanionFiberCount

/-! The sharp common bound on both whole families, quantified over arbitrary six-dimensional laws. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ} {t : Parameter}

theorem companion_law_eq (x y : ℂ) :
    Pencil.law x ∈ lawOrbit (Pencil.law y) ↔ label (toSlope x) = label (toSlope y) := by
  rw [companion_iff,companion_orbit,family_orbit]

theorem companion_possible (β : Law 6) : possible {w | Pencil.law w ∈ lawOrbit β} := by
  by_cases h : ∃ w, Pencil.law w ∈ lawOrbit β
  · obtain ⟨w,hw⟩ := h
    rw [← lawOrbit_eq hw,companion_orbit]
    by_cases hg : Good (toSlope w)
    · obtain ⟨t,_,ht⟩ := chart_value hg
      rw [show lawOrbit (family (toSlope w)) = orbit (generic t)
        from lawOrbit_eq (family_iff.mpr ht)]
      change possible (companionFiber t)
      obtain ⟨hf,hc⟩ := companion_count t
      exact ⟨hf,by rw [hc]; split_ifs <;> simp⟩
    rw [show lawOrbit (family (toSlope w)) = orbit (discrete 3)
      from lawOrbit_eq (bad_class hg),companion_repeated]
    exact ⟨by simp,.inr (.inl (Set.ncard_pair zero_ne_one))⟩
  rw [show {w | Pencil.law w ∈ lawOrbit β} = ∅ from Set.not_nonempty_iff_eq_empty.mp h]
  simp [possible]

theorem six_bound (β : Law 6) :
    {w | Pencil.law w ∈ lawOrbit β}.Finite ∧ {w | Pencil.law w ∈ lawOrbit β}.ncard ≤ 6 ∧
    {x | family x ∈ lawOrbit β}.Finite ∧ {x | family x ∈ lawOrbit β}.ncard ≤ 6 := by
  obtain ⟨h,hc⟩ := companion_possible β
  obtain ⟨g,gc⟩ := affine_count β
  exact ⟨h,by omega,g,by omega⟩

theorem six_attained :
    ∃ β : Law 6, {w | Pencil.law w ∈ lawOrbit β}.ncard = 6 ∧
      {x | family x ∈ lawOrbit β}.ncard = 6 := by
  let t : Parameter := ⟨some 1,by norm_num [TerminalQuartic.special]⟩
  refine ⟨(rep (generic t)).val,?_,?_⟩
  · change (companionFiber t).ncard = 6
    rw [(companion_count t).2]
    simp [t]
  change {x | family x ∈ orbit (generic t)}.ncard = 6
  rw [(family_count t).2]
  simp [t]

end FiniteHilbert.Segre.Four.Chart
