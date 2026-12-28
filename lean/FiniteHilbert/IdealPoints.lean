import FiniteHilbert.PresentationSection

/-!
# Individual presentation ideals are closed points
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Presentation

variable {H : HF}

theorem Normalized.point_eq {p q : Space H} {u v : Marks H} {f g : QuotMap H}
    (hf : Normalized p u f) (hg : Normalized q v g) (he : coords f = coords g) :
    p = q :=
  Space.ext (chart_ideal_unique (z := coords f) hf.2 (fun _ _ ↦ rfl) hg.2
    (fun i j ↦ congrFun he (i,j)))

instance (H : HF) : T1Space (Space H) where
  t1 p := by
    rw [← isOpen_compl_iff,open_iff_chart]
    intro u a ha
    change a.point ≠ p at ha
    by_cases h : ∃ q, Normalized p u q
    · obtain ⟨q,hq⟩ := h
      have hn : ¬ (∀ i, chartCoords a i = coords q i) := fun he ↦
        ha (a.norm.point_eq hq (funext he))
      obtain ⟨i,hi⟩ := not_forall.mp hn
      refine ⟨X i - C (coords q i),by simp [sub_ne_zero,hi],?_⟩
      intro b hb he
      have hm : Normalized p u b.q := (show b.point = p from he) ▸ b.norm
      exact hb (by simp [chartCoords,hm.unique hq])
    refine ⟨1,by simp,fun b _ he ↦ h ⟨b.q,?_⟩⟩
    exact (show b.point = p from he) ▸ b.norm

end FiniteHilbert.Presentation
