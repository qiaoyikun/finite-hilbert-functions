import FiniteHilbert.PolynomialTests
import FiniteHilbert.ScalarTable

/-! The annihilator of the d-th power, and the first-degree projection. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.ScalarTail

variable {e d m : ℕ} (B : Frame e d m) (c : Coeff)

def kept (i : Idx e d) : Prop := 0 < yp i ∨ e < xp i+d
def K := Submodule.span ℂ (B '' {i | kept i})

theorem pp {p q : ℕ} (hd : 2 ≤ d) (he : d ≤ e) (hp : 0 < p) (hq : 0 < q) :
    law B c (P B p) (P B q) = P B (p+q) := by
  simpa using mul B c hd he (show 0 < p+0 from hp) (show 0 < q+0 from hq)

theorem powerTest (hd : 2 ≤ d) (he : d ≤ e) (n : ℕ) :
    PowerTest (P B 1) n (law B c) = P B (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PowerTest,ih,pp B c hd he (by omega) (by omega),Nat.add_comm 1]

theorem annihilate (hd : 2 ≤ d) (he : d ≤ e)
    (u : Vec m) (hu : u ∈ powerFromOne (law B c) (d-1)) :
    K B ≤ LinearMap.ker (law B c u) := by
  rw [powers B c hd he] at hu
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change kept i at hi
  unfold kept at hi
  rw [SetLike.mem_coe,LinearMap.mem_ker,comm]
  suffices Words.layer B degree (d-1) ≤ LinearMap.ker (law B c (B i)) from this hu
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change d-1 ≤ degree j at hj
  rw [SetLike.mem_coe, LinearMap.mem_ker, law_basis]
  have := degree_eq j
  have := pos i
  by_cases h : 0 < yp i+yp j
  · exact W_stop B c h (by omega)
  exact W_high B c he (by omega)

theorem kernel (hd : 2 ≤ d) (he : d ≤ e) :
    LinearMap.ker (law B c (PowerTest (P B 1) (d-1) (law B c))) = K B := by
  apply le_antisymm _ (annihilate B c hd he _ (powerTest_mem _ _ _))
  rw [powerTest B c hd he, Nat.sub_add_cancel (by omega)]
  let R : EndVec m := B.constr ℂ fun i ↦ P B (xp i-d)
  let T : EndVec m := LinearMap.id - R.comp (law B c (P B d))
  have h : ⊤ ≤ (K B).comap T := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    by_cases hi : kept i
    · have hk : B i ∈ K B := Submodule.subset_span ⟨i,hi,rfl⟩
      have hm := annihilate B c hd he (P B d)
        (by rw [← W_zero B c];exact reach B c hd he (by omega)) hk
      rw [LinearMap.mem_ker] at hm
      simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hm,
        map_zero,sub_zero] using hk
    rcases i with i|⟨j,i⟩
    · simp only [kept,xp,yp] at hi
      have hl : d+(i.val+1) ≤ e := by omega
      simp only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
      have hp : law B c (P B d) (B (.inl i)) = P B (d+(i.val+1)) := by
        rw [← P_basis, pp B c hd he (by omega) (by omega)]
      rw [hp]
      have hR : R (P B (d+(i.val+1))) = B (.inl i) := by
        rw [P,dif_pos ⟨by omega,hl⟩]
        simp only [R,Basis.constr_basis,xp]
        rw [show d+(i.val+1)-1+1-d = i.val+1 by omega,P_basis]
      rw [hR,sub_self]
      exact Submodule.zero_mem _
    exact False.elim (hi (.inl (Nat.succ_pos _)))
  intro u hu
  have ht : T u ∈ K B := h Submodule.mem_top
  rw [LinearMap.mem_ker] at hu
  simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hu,
    map_zero,sub_zero] using ht

def Y := W B 0 0 1

theorem W_y (hd : 2 ≤ d) : W B c 0 1 = Y B := by
  rw [Y,W_mixed B c (by omega) (by omega),W_mixed B 0 (by omega) (by omega)]

theorem Y_mem (hd : 2 ≤ d) : Y B ∈ K B := by
  rw [Y,W_mixed B 0 (by omega) (by omega)]
  exact Submodule.subset_span ⟨.inr _,.inl (by rw [yp_mixed];decide),rfl⟩

theorem lift (f : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    ∃ F : Law m → Vec m, PolyVector F ∧ F (law B f) = Y B ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (law B c a b) = z (g a) (g b)) →
        ∃ v ∈ K B, g v = F z :=
  lift_vector _ _ _ _ _ (annihilate B c hd he) (kernel B f hd he) (Y_mem B hd)

def front : EndVec m :=
  B.constr ℂ fun i ↦ if xp i+yp i = 1 then B i else 0

theorem front_basis (i) :
    front B (B i) = if xp i+yp i = 1 then B i else 0 := Basis.constr_basis _ _ _ _

theorem front_decomp (v : Vec m) :
    ∃ a b : ℂ, front B v = a • P B 1 + b • Y B := by
  have hv : v ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    rw [front_basis]
    split
    next hi =>
      rw [← W_basis B 0 i]
      rcases (by omega : xp i = 1 ∧ yp i = 0 ∨ xp i = 0 ∧ yp i = 1) with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact ⟨1,0,by simp [hx,hy]⟩
      exact ⟨0,1,by simp [hx,hy,Y]⟩
    exact ⟨0,0,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,b,hu⟩ := hu
    obtain ⟨r,t,hv⟩ := hv
    exact ⟨a+r,b+t,by rw [map_add,hu,hv,add_smul,add_smul,add_add_add_comm]⟩
  | smul t u _ hu =>
    obtain ⟨a,b,hu⟩ := hu
    exact ⟨t*a,t*b,by rw [map_smul,hu,smul_add,smul_smul,smul_smul]⟩

theorem front_K (he : d < e) {v : Vec m} (hv : v ∈ K B) :
    ∃ b : ℂ, front B v = b • Y B := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    change 0 < yp i ∨ e < xp i+d at hi
    rw [front_basis]
    split
    · exact ⟨1,by rw [← W_basis B 0 i,show xp i = 0 by omega,show yp i = 1 by omega,one_smul];rfl⟩
    exact ⟨0,by simp⟩
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,hu⟩ := hu
    obtain ⟨b,hv⟩ := hv
    exact ⟨a+b,by rw [map_add,hu,hv,add_smul]⟩
  | smul t u _ hu =>
    obtain ⟨a,hu⟩ := hu
    exact ⟨t*a,by rw [map_smul,hu,smul_smul]⟩

end FiniteHilbert.ScalarTail
