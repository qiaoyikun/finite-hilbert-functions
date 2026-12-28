import FiniteHilbert.NinePlane
import FiniteHilbert.MovingDual

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}
local notation "β" => law B D
local notation "γ" => law B E

def AdmissiblePair (B : BasisAt e m) (D : Data) (x y z : Vec m) : Prop :=
  (D.p = 0 → y ∈ K B 2 ∧ z ∈ K B 2) ∧
  (D.p ≠ 0 → ∃ r s : ℂ, let u := r • P B (e-2) + s • Y B; law B D (law B D x x) u = 0 ∧ y ∈ plus B u ∧ z ∈ plus B u)

theorem lift_pair (he : 3 ≤ e) (hD : Valid D) :
    ∃ y z : Law m → Vec m, PolyVector y ∧ PolyVector z ∧ y γ = Y B ∧ z γ = Z B ∧
      ∀ w (T : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, T (β a b) = w (T a) (T b)) →
        ∀ x, T x = P B 1 → ∃ a b, AdmissiblePair B D x a b ∧ T a = y w ∧ T b = z w := by
  let c := P B 1
  let S := fun w : Law m ↦ w (w c c)
  have hs : PolynomialOperator S := fun v ↦
    ((PolyVector.const c).mul (PolyVector.const c)).mul (PolyVector.const v)
  have hk : LinearMap.ker (S γ) = K B 2 := by
    unfold S c
    rw [mul_P B E (by decide) (by decide)]
    exact kernel_two B E he
  obtain ⟨U,hU,hid,hl⟩ := MovingKernel.lift S hs γ
  rw [hk] at hl
  refine ⟨fun w ↦ U w (Y B),fun w ↦ U w (Z B),hU _,hU _,hid _,hid _,?_⟩
  intro w T hT x hx
  have L (M : Submodule ℂ (Vec m)) (hm : M ≤ LinearMap.ker (β (β x x)))
      (hd : finrank ℂ M = finrank ℂ (K B 2)) :
      ∃ a ∈ M, ∃ b ∈ M, T a = U w (Y B) ∧ T b = U w (Z B) := by
    have ht : M.map T.toLinearMap ≤ LinearMap.ker (S w) := by
      rintro _ ⟨a,ha,rfl⟩
      change w (w (P B 1) (P B 1)) (T a) = 0
      rw [← hx,← hT,← hT,LinearMap.mem_ker.mp (hm ha),map_zero]
    have lab := hl w _ ht ((T.finrank_map_eq M).trans hd)
    obtain ⟨a,ha,ha'⟩ := lab _ (K_mem B 2 .y)
    obtain ⟨b,hb,hb'⟩ := lab _ (K_mem B 2 .z)
    exact ⟨a,ha,b,hb,ha',hb'⟩
  have hp : β x x ∈ powerFromOne β 1 := law_mul_mem x Submodule.mem_top
  by_cases h : D.p = 0
  · obtain ⟨a,ha,b,hb,ha',hb'⟩ := L _ (passive_ker B D he hD h _ hp) rfl
    exact ⟨a,b,⟨fun _ ↦ ⟨ha,hb⟩,fun nh ↦ (nh h).elim⟩,ha',hb'⟩
  obtain ⟨r,s,hm,hd⟩ := plane B D he hD hp
  obtain ⟨a,ha,b,hb,ha',hb'⟩ := L _ hm hd
  have hu : r • P B (e-2) + s • Y B ∈ plus B (r • P B (e-2) + s • Y B) :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact ⟨a,b,⟨fun hp ↦ (h hp).elim,fun _ ↦ ⟨r,s,hm hu,ha,hb⟩⟩,ha',hb'⟩

def readW := B.coord (.inr .w)
def readP (he : 3 ≤ e) := B.coord (.inl ⟨1,by omega⟩)
def readX (he : 3 ≤ e) := B.coord (.inl ⟨e-1,by omega⟩)

theorem read_low (he : 3 ≤ e) (hD : Valid D) :
    ∀ v ∈ powerFromOne β 2, readW B v = 0 ∧ readP B he v = 0 := by
  intro v hv
  suffices powerFromOne β 2 ≤ LinearMap.ker (readW B) ⊓ LinearMap.ker (readP B he) from this hv
  rw [powers B D he hD,Words.layer,Submodule.span_le]
  rintro _ ⟨i|i,h,rfl⟩
  · change 2 ≤ i.val at h
    have hi : i ≠ ⟨1,by omega⟩ := by intro hi;have := congrArg Fin.val hi; simp at this;omega
    simp [readW,readP,Basis.coord_apply,Finsupp.single_apply,hi]
  change 2 ≤ wt (e := e) (.inr i) at h
  cases i <;> simp [wt] at h

theorem lift_readW (he : 3 ≤ e) (hD : Valid D) (hE : Valid E) :
    ∃ f : Law m → Dual ℂ (Vec m), PolyDual f ∧ f γ = readW B ∧
      ∀ w ∈ lawOrbit β, (∀ v ∈ powerFromOne w 2, f w v = 0) ∧
        f w (w (P B 1) (P B 1)) = 0 := by
  have hd : finrank ℂ (powerFromOne β 2) = finrank ℂ (powerFromOne γ 2) := by
    rw [powers B D he hD,powers B E he hE]
  obtain ⟨f,hf,ef,zf⟩ := lift_dual β γ 2 hd (readW B) (fun v h ↦ (read_low B he hE v h).1)
  obtain ⟨g,hg,eg,zg⟩ := lift_dual β γ 2 hd (readP B he) (fun v h ↦ (read_low B he hE v h).2)
  let t := fun w : Law m ↦ w (P B 1) (P B 1)
  have ht := (PolyVector.const (m := m) (P B 1)).mul (PolyVector.const (P B 1))
  refine ⟨fun w ↦ g w (t w) • f w - f w (t w) • g w,?_,?_,?_⟩
  · intro v hv
    exact ((hg t ht).mul (hf v hv)).sub ((hf t ht).mul (hg v hv))
  · dsimp only
    rw [ef,eg]
    unfold t
    rw [mul_P B E (by decide) (by decide)]
    simp [readP,readW,P,Basis.coord_apply,show 2 ≤ e by omega]
  intro w hw
  constructor
  · intro v hv
    simp [zf w hw _ hv,zg w hw _ hv]
  simp only [t,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm,sub_self]

end FiniteHilbert.Nine
