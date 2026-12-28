import FiniteHilbert.RootMobius

/-!
# Ordered projective matching by equalities in the coefficient field
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def SameBlocks {K : Type*} (u v : Fin d → K) :=
  ∀ i j, u i = u j ↔ v i = v j

def Test {K : Type*} [Ring K] (u v : Fin d → K) :=
  SameBlocks u v ∧ ∀ i j k l, Cross (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l)

section

variable {K : Type*} {u v : Fin d → K}

theorem SameBlocks.triple (hs : SameBlocks u v) {i j k}
    (h : Triple (u i) (u j) (u k)) : Triple (v i) (v j) (v k) :=
  ⟨mt (hs i j).mpr h.1,mt (hs i k).mpr h.2.1,mt (hs j k).mpr h.2.2⟩

variable [Field K]

theorem mobius_of_few (hs : SameBlocks u v)
    (hf : ¬∃ i j k, Triple (u i) (u j) (u k)) : Mobius u v := by
  classical
  by_cases hc : ∀ i j, u i = u j
  · cases isEmpty_or_nonempty (Fin d) with
    | inl h₀ => exact Mobius.affine 0 1 one_ne_zero (fun i ↦ isEmptyElim i)
    | inr h₁ =>
      obtain ⟨j⟩ := h₁
      apply Mobius.affine (v j - u j) 1 one_ne_zero
      intro i
      rw [(hs i j).mp (hc i j),hc i j,one_mul,sub_add_cancel]
  push_neg at hc
  obtain ⟨i,j,hij⟩ := hc
  let b := (v j - v i) / (u j - u i)
  have hu := sub_ne_zero.mpr hij.symm
  have hb : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (mt (hs j i).mpr hij.symm)) hu
  apply Mobius.affine (v i-b*u i) b hb
  intro k
  by_cases hi : u k = u i
  · rw [(hs k i).mp hi,hi,sub_add_cancel]
  have hj : u k = u j := by
    by_contra hn
    exact hf ⟨i,j,k,hij,Ne.symm hi,Ne.symm hn⟩
  rw [(hs k j).mp hj,hj]
  have he : b * (u j-u i) = v j-v i := div_mul_cancel₀ _ hu
  linear_combination -he

theorem Test.mobius (h : Test u v) : Mobius u v := by
  by_cases ht : ∃ i j k, Triple (u i) (u j) (u k)
  · obtain ⟨i,j,k,hk⟩ := ht
    exact mobius_cross hk (h.1.triple hk) (h.2 i j k)
  exact mobius_of_few h.1 ht

end

theorem images.blocks (h : v ∈ images u) : SameBlocks u v :=
  fun _ _ ↦ ⟨images.repeat_eq h,images.repeat_eq (images.inverse h)⟩

theorem images.test (h : v ∈ images u) : Test u v :=
  ⟨images.blocks h,cross_of_images h⟩

theorem images_of_cross {i j k : Fin d} (h : Triple (u i) (u j) (u k))
    (h' : Triple (v i) (v j) (v k))
    (he : ∀ l, Cross (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l)) :
    v ∈ images u :=
  ⟨(normal h).trans (normal h').symm,fun l ↦ (cross_iff h h').mp (he l)⟩

theorem lift_test {K : Type*} [Field K] (ι : K →+* ℂ) (s t : Fin d → K) :
    ι ∘ t ∈ images (ι ∘ s) ↔ Test s t := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.mobius.lift ι⟩
  simpa only [Test,SameBlocks,Function.comp_apply,ι.injective.eq_iff,cross_map] using images.test h

theorem descent {K : Type*} [Field K] (ι : K →+* ℂ) (s t : Fin d → K) :
    ι ∘ t ∈ images (ι ∘ s) ↔ Mobius s t :=
  ⟨fun h ↦ ((lift_test ι s t).mp h).mobius, Mobius.lift ι⟩

theorem test_iff : Test u v ↔ v ∈ images u :=
  (lift_test (RingHom.id ℂ) u v).symm

theorem images.trans {w : Vec d} (h₁ : v ∈ images u) (h₂ : w ∈ images v) :
    w ∈ images u := by
  obtain ⟨g,hg⟩ := h₁
  obtain ⟨f,hf⟩ := h₂
  refine ⟨g.trans f,fun i ↦ ?_⟩
  have he : f (g (tip (u i))) = g (tip (u i)) 0 • f (tip (v i)) :=
    (congrArg f (line_rep (hg i))).trans (f.map_smul _ _)
  change OnLine (f (g (tip (u i)))) (w i)
  have hw : f (tip (v i)) 1 = w i * f (tip (v i)) 0 := hf i
  rw [he]
  simp only [OnLine,Pi.smul_apply,smul_eq_mul,hw]
  ring

theorem images.fixed (h : v ∈ images u) {i j k : Fin d}
    (ht : Triple (u i) (u j) (u k))
    (hi : v i = u i) (hj : v j = u j) (hk : v k = u k) : u = v := by
  ext l
  have he := cross_of_images h i j k l
  rw [hi,hj,hk] at he
  exact (cross_injective ht).mp he

theorem match_three {i j k : Fin d} (hs : SameBlocks u v)
    (ht : Triple (u i) (u j) (u k)) (hc : ∀ l, u l = u i ∨ u l = u j ∨ u l = u k) :
    v ∈ images u := by
  refine images_of_cross ht (hs.triple ht) (fun l ↦ ?_)
  rcases hc l with hl|hl|hl <;>
    rw [hl,(hs _ _).mp hl] <;> simp [Cross,num]
  ring

end FiniteHilbert.BinaryForms
