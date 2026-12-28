import FiniteHilbert.SingularMembers
import FiniteHilbert.SingularClasses
import FiniteHilbert.ActiveGenerators

/-! The class-level singular locus is closed under specialization. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil

open RegularPencil
variable {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

theorem expand_pair (l : Dual ℂ (Vec 2)) (z : Vec 2) :
    l z = z 0 * l ![1,0] + z 1 * l ![0,1] := by
  have he : z = z 0 • (![1,0] : Vec 2) + z 1 • (![0,1] : Vec 2) := by
    funext i
    fin_cases i <;> simp
  calc
    l z = l (z 0 • (![1,0] : Vec 2) + z 1 • (![0,1] : Vec 2)) := congrArg l he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

theorem singular_iff : Singular A ↔ EntirelySingular A := by
  constructor
  · intro h l
    let r := l ![1,0]
    let s := l ![0,1]
    by_cases hn : r ≠ 0 ∨ s ≠ 0
    · obtain ⟨x,hx,he⟩ := h r s hn
      refine ⟨x,hx,fun y ↦ ?_⟩
      have hy := DFunLike.congr_fun he y
      change r * tensor A x y 0 + s * tensor A x y 1 = 0 at hy
      rw [expand_pair,mul_comm,mul_comm (tensor A x y 1)]
      exact hy
    obtain ⟨x,hx,_⟩ := h 1 0 (Or.inl one_ne_zero)
    push_neg at hn
    unfold r s at hn
    exact ⟨x,hx,fun y ↦ by rw [expand_pair,hn.1,hn.2,mul_zero,mul_zero,zero_add]⟩
  intro h r s _
  obtain ⟨x,hx,he⟩ := h (r • first + s • second)
  exact ⟨x,hx,LinearMap.ext fun y ↦ he y⟩

theorem singular_of_inactive (h : ¬Function.Injective (tensor A)) : Singular A := by
  rw [← essential_iff,Essential] at h
  push_neg at h
  obtain ⟨v,hv,hw,hn⟩ := h
  intro r s _
  exact ⟨v,hn,by simp [hv,hw]⟩

def locus (n : ℕ) : Set (Classes [1,n,2]) :=
  {c | ∃ A : Projection n 2, law A ∈ orbit c ∧ Singular A}

theorem singular_of_le (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : b ≤ a) (hs : Singular A) : Singular B :=
  singular_iff.mpr ((singular_iff.mp hs).specialize ((le_restricts ha hb).mp h))

theorem in_locus (ha : law A ∈ orbit a) : a ∈ locus n ↔ Singular A := by
  constructor
  · rintro ⟨P,hP,h⟩
    exact singular_of_le hP ha le_rfl h
  exact fun h ↦ ⟨A,ha,h⟩

theorem lower (n : ℕ) : IsLowerSet (locus n) := by
  rintro a b h ⟨A,ha,hs⟩
  obtain ⟨B,hb⟩ := projection_in_orbit b
  exact ⟨B,hb,singular_of_le ha hb h hs⟩

end FiniteHilbert.SingularPencil
