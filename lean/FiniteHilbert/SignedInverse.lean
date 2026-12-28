import FiniteHilbert.SignedGenerators

/-!
# Recovering the entire signed quartic on the chart
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {F : Vec 7 →ₗ[ℂ] A.carrier}

theorem Presented.recover (h : Presented A x y p) (ha : HasHilbert A H)
    (hp : p.valid) (h₀ : p.form.a = 1)
    (h₁ : f (x^3) = 1) (h₂ : f (x^2*y) = 0) (h₃ : g (x^3) = 0) (h₄ : g (x^2*y) = 1) :
    Has A p := by
  obtain ⟨u,v,_⟩ := products h.gen
  refine ⟨x,y,f,g,h.gen,frame_of_onto ha (fun a b ↦
    ⟨a • x^3 + b • (x^2*y),
     (powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ u) ((powerSpace A 3).smul_mem _ v),
     by simp [h₁,h₂],by simp [h₃,h₄]⟩),?_⟩
  have hi := hp.2
  rw [Q.I,h₀,one_mul] at hi
  ext <;> simp only [read,tag,bracket,h.xy2,h.y3,map_add,map_smul,h₁,h₂,h₃,h₄,smul_eq_mul,h₀]
  all_goals first | ring1 | linear_combination -hi

theorem inverse (ha : HasHilbert A H) (hp : p.valid) (h₀ : p.form.a = 1)
    (h : ModelsLaw A (law p)) : Has A p := by
  obtain ⟨F,hi,hr,hm⟩ := h
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let π (i : Fin 7) : Dual ℂ A.carrier := (LinearMap.proj i).comp G
  have he (i j : Fin 7) : π i (F (B j)) = B j i := by
    exact congrFun (LinearMap.congr_fun hG (B j)) i
  have h5 : F (B 5) = F (B 0)^3 := by simpa [xp,yp] using model_basis hm 5
  have h6 : F (B 6) = F (B 0)^2*F (B 1) := by simpa [xp,yp] using model_basis hm 6
  apply (from_model hr hm).recover (f := π 5) (g := π 6) ha hp h₀
  all_goals
    simp only [← h5,← h6,he]
    simp [B,Pi.single_apply]

end FiniteHilbert.BinaryPencil
