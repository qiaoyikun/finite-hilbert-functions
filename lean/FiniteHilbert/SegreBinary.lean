import FiniteHilbert.SegrePatterns
import FiniteHilbert.RootMatchTest
import FiniteHilbert.BinaryDiagramAll
import Mathlib.Data.List.FinRange

/-! Comparison of simple block lists with the binary-form diagrams in arbitrary degree. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {m : ℕ} {u v : Vec m}

theorem roots_of_match (hu : Function.Injective u) (h : Match (singles u) (singles v)) :
    ∃ σ : Equiv.Perm (Fin m), v ∘ σ ∈ images u := by
  obtain ⟨a,b,c,d,hd,hn,he⟩ := h
  have ha (i) : a+b*u i ≠ 0 := hn (u i,1) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hx (i) : ∃ j, v j = move a b c d (u i) := by
    have hh : (move a b c d (u i),1) ∈ singles v :=
      he.mem_iff.mp (List.mem_map.mpr ⟨(u i,1),List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hh
    exact ⟨j,congrArg Prod.fst hj⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro i j hij
    apply hu
    apply (move_inj hd (ha i) (ha j)).mp
    rw [← hf,← hf,hij]
  let σ := Equiv.ofBijective f hi.bijective_of_finite
  refine ⟨σ,(descent (RingHom.id ℂ) u (v ∘ σ)).mpr ⟨d,c,b,a,?_,?_⟩⟩
  · exact sub_ne_zero.mp (by rwa [mul_comm c])
  intro i
  change c+u i*d = v (f i)*(a+u i*b)
  rw [hf,move,mul_comm (u i) d,mul_comm (u i) b,div_mul_cancel₀ _ (ha i)]

theorem match_of_roots (h : ∃ σ : Equiv.Perm (Fin m), v ∘ σ ∈ images u) :
    Match (singles u) (singles v) := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨d,c,b,a,hd,he⟩ := (descent (RingHom.id ℂ) u (v ∘ σ)).mp hσ
  have hn (i) : a+b*u i ≠ 0 := by
    rw [mul_comm b]
    exact denominator_ne hd (he i)
  refine ⟨a,b,c,d,sub_ne_zero.mpr (by rwa [mul_comm b]),?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hn i
  have hp : moved (singles u) a b c d = singles (v ∘ σ) := by
    rw [moved,singles,List.map_ofFn,singles]
    apply congrArg List.ofFn
    funext i
    refine Prod.ext ?_ rfl
    change move a b c d (u i) = (v ∘ σ) i
    rw [move,div_eq_iff (hn i),mul_comm d,mul_comm b]
    exact he i
  rw [hp]
  exact σ.ofFn_comp_perm (fun i ↦ (v i,1))

theorem binary_eq {H : HF} (D : BinaryForms.Diagram H m) (hu : Function.Injective u) :
    Match (singles u) (singles v) ↔ D.map u = D.map v :=
  (Iff.intro (roots_of_match hu) match_of_roots).trans (D.same u v).symm

end FiniteHilbert.Segre.Four
