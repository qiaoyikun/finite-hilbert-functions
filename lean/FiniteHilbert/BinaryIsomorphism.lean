import FiniteHilbert.BinaryClass
import FiniteHilbert.BinaryVieta
import FiniteHilbert.RootIncidence

/-!
# Isomorphism means projective equivalence of the unordered roots
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {L : HF} (h : Shape (two L) 1)

variable {u v : Vec (deg L)}

theorem same_product (g : GL₂) (x : Fin (deg L) → Vec 2)
    (hx : Terminal.product (two L) x ≠ 0) (c : Vec (deg L))
    (he : ∀ i, g (tip (u i)) = c i • x i) :
    algebra h u = h.point hx := by
  obtain ⟨f,hf⟩ := realize (H := two L) g
  apply (h.point_iff _ _).mpr
  refine ⟨f,∏ i, c i,Finset.prod_ne_zero_iff.mpr ?_,?_⟩
  · intro i _ hi
    exact change_ne g _ ((he i).trans (by rw [hi,zero_smul]))
  have e : g ∘ (tip ∘ u) = fun i ↦ c i • x i := funext he
  rw [affine,action_product hf]
  exact (congrArg (Terminal.product (two L)) e).trans (product_smul (H := two L) x c)

theorem same_of_images (hv : v ∈ images u) : algebra h u = algebra h v := by
  obtain ⟨g,hg⟩ := hv
  exact same_product h g (tip ∘ v) (affine_ne v) (fun i ↦ g (tip (u i)) 0)
    (fun i ↦ line_rep (hg i))

theorem normalize_product {x : Fin (deg L) → Vec 2} {c : ℂ}
    (hc : c ≠ 0) (he : Terminal.product (two L) x = c • affine L v) :
    ∃ w : Vec (deg L), (∀ i, OnLine (x i) (w i)) ∧ affine L w = affine L v := by
  have hp : ∏ i, x i 0 = c := by
    have eq := congrArg (coefficient L (deg L)) he
    rw [map_smul,affine_monic,smul_eq_mul,mul_one,highest,sample_product] at eq
    change (∏ i, SymSq.dual 2 (x i) ![1,0]) = c at eq
    simpa [dot_two] using eq
  let w := fun i ↦ x i 1 / x i 0
  have hw (i) : OnLine (x i) (w i) :=
    (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mp (hp ▸ hc : ∏ i, x i 0 ≠ 0)
      i (Finset.mem_univ _))).symm
  refine ⟨w,hw,?_⟩
  have e : Terminal.product (two L) x = c • affine L w :=
    calc
      _ = Terminal.product (two L) (fun i ↦ x i 0 • tip (w i)) :=
        congrArg _ (funext fun i ↦ line_rep (hw i))
      _ = _ := (product_smul (H := two L) (tip ∘ w)
        (fun i ↦ x i 0)).trans (by rw [hp]; rfl)
  exact smul_right_injective _ hc (e.symm.trans he)

theorem algebra_eq : algebra h u = algebra h v ↔
    ∃ σ : Equiv.Perm (Fin (deg L)), v ∘ σ ∈ images u := by
  constructor
  · intro e
    obtain ⟨f,c,hc,he⟩ := (h.point_iff _ _).mp e
    obtain ⟨g,hg⟩ := linear_part (H := two L) (by simp [lastDegree,two]) f
    unfold affine at he
    rw [action_product hg] at he
    obtain ⟨w,hw,ha⟩ := normalize_product (L := L) (v := v) (x := g ∘ tip ∘ u) hc he
    obtain ⟨σ,rfl⟩ := affine_eq.mp ha
    exact ⟨σ,g,hw⟩
  rintro ⟨σ,hσ⟩
  exact (same_of_images h hσ).trans (algebra_perm h v σ)

end FiniteHilbert.BinaryForms
