import FiniteHilbert.SignedQuartic
import HilbertModality.BinaryPowersChoice

/-!
# Two coordinates on the socle layer
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

structure Frame (A : LocalModel) (f g : Dual ℂ A.carrier) : Prop where
  separate : ∀ {x y : A.carrier}, x ∈ maximal A ^ 3 → y ∈ maximal A ^ 3 →
    f x = f y → g x = g y → x = y
  onto : ∀ a b : ℂ, ∃ x ∈ maximal A ^ 3, f x = a ∧ g x = b

theorem frame_of_onto (ha : HasHilbert A H) (h :
    ∀ a b : ℂ, ∃ x ∈ maximal A ^ 3, f x = a ∧ g x = b) : Frame A f g := by
  let F := (f.prod g).comp (powerSpace A 3).subtype
  have hs : Function.Surjective F := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx,hf,hg⟩ := h a b
    exact ⟨⟨x,hx⟩,Prod.ext hf hg⟩
  have hd : finrank ℂ (powerSpace A 3) = finrank ℂ (ℂ × ℂ) := by
    rw [ha.power_rank]
    simp [H]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact ⟨fun {x y} hx hy hf hg ↦ congrArg Subtype.val
    (hi (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Prod.ext hf hg)),h⟩

theorem exists_frame (ha : HasHilbert A H) : ∃ f g, Frame A f g := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (M := powerSpace A 3) (M' := ℂ × ℂ)
    (by rw [ha.power_rank]; simp [H])
  obtain ⟨F,hF⟩ := LinearMap.exists_extend e.toLinearMap
  refine ⟨(LinearMap.fst ℂ ℂ ℂ).comp F,(LinearMap.snd ℂ ℂ ℂ).comp F,frame_of_onto ha ?_⟩
  intro a b
  obtain ⟨v,hv⟩ := e.surjective (a,b)
  have he : F v.val = (a,b) := (LinearMap.congr_fun hF v).trans hv
  exact ⟨v.val,v.property,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem Frame.scale (h : Frame A f g) (hl : l ≠ 0) : Frame A (l • f) g := by
  constructor
  · intro x y hx hy hf hg
    exact h.separate hx hy (mul_left_cancel₀ hl hf) hg
  intro a b
  obtain ⟨x,hx,hf,hg⟩ := h.onto (l⁻¹*a) b
  exact ⟨x,hx,by change l*f x = a; rw [hf,mul_inv_cancel_left₀ hl],hg⟩

theorem Frame.expand (h : Frame A f g) (r : Dual ℂ A.carrier) :
    ∃ a b : ℂ, ∀ x ∈ maximal A ^ 3, r x = a*f x + b*g x := by
  obtain ⟨u,hu,hfu,hgu⟩ := h.onto 1 0
  obtain ⟨v,hv,hfv,hgv⟩ := h.onto 0 1
  refine ⟨r u,r v,fun x hx ↦ ?_⟩
  have he : f x • u + g x • v = x := h.separate
    ((powerSpace A 3).add_mem ((powerSpace A 3).smul_mem _ hu) ((powerSpace A 3).smul_mem _ hv))
    hx (by simp [hfu,hfv]) (by simp [hgu,hgv])
  calc
    r x = r (f x • u + g x • v) := congrArg r he.symm
    _ = _ := by simp [mul_comm]

theorem cubic_ext (ha : HasHilbert A H) (h : Gen A x y)
    (r : Dual ℂ A.carrier) (h₀ : r (x^3) = 0) (h₁ : r (x^2*y) = 0)
    (h₂ : r (x*y^2) = 0) (h₃ : r (y^3) = 0) :
    ∀ z ∈ maximal A ^ 3, r z = 0 := by
  let J : Ideal A.carrier := {
    carrier := { z | z ∈ maximal A ^ 3 ∧ r z = 0 }
    zero_mem' := ⟨Ideal.zero_mem _,map_zero r⟩
    add_mem' := fun {u v} hu hv ↦ ⟨Ideal.add_mem _ hu.1 hv.1,by rw [map_add,hu.2,hv.2,add_zero]⟩
    smul_mem' := by
      intro t z hz
      refine ⟨Ideal.mul_mem_left _ t hz.1,?_⟩
      obtain ⟨a,ht⟩ := A.sub_scalar_mem t
      have he : z*(t-algebraMap ℂ A.carrier a) ∈ maximal A ^ 4 := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hz.1 ht
      rw [show maximal A ^ 4 = ⊥ from ha.2.2.1,Ideal.mem_bot] at he
      have ht' : t • z = a • z := by
        rw [smul_eq_mul,Algebra.smul_def]
        linear_combination he
      rw [ht',map_smul,hz.2,smul_zero] }
  have hj : maximal A ^ 3 ≤ J := by
    apply Lifting.powers h
    intro i j hij
    refine ⟨?_,?_⟩
    · rw [← hij,pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h.left i) (Ideal.pow_mem_pow h.right j)
    have hj : j ≤ 3 := by omega
    interval_cases j <;> have hi : i = _ := (Nat.eq_sub_of_add_eq hij) <;>
      norm_num at hi <;> subst i <;> simp [h₀,h₁,h₂,h₃]
  exact fun z hz ↦ (hj hz).2

end FiniteHilbert.BinaryPencil
