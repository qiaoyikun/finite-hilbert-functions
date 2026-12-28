import FiniteHilbert.NineCubic
import FiniteHilbert.NinePassive

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

open Ternary Ternary.Nine
variable {A : LocalModel} {e s : ℕ} {a b c d l f g j p : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem normal (ha : HasHilbert A (F s)) : Listed A (s+3) := by
  have h2 : layerRank A 2 = 2 := by rw [ha.2.2.2];rfl
  have h3 : layerRank A 3 = 1 := by rw [ha.2.2.2];rfl
  have hn := ha.2.2.1
  have he := ha.2.1
  have hd : lastDegree (F s) = s+3 := by simp [F,Ternary.Nine.F,block,lastDegree]
  rw [hd] at hn he
  have ht : finrank ℂ (powerSpace A (s+3)) = 1 := by
    rw [ha.power_rank]
    change (List.drop (s+3) ([1,3,2] ++ List.replicate (s+1) 1)).sum = 1
    rw [show s+3 = ([1,3,2] : HF).length+s by simp;omega,List.drop_append]
    simp [List.drop_replicate,List.sum_replicate]
  obtain ⟨_,_,_,h⟩ := generators ha
  obtain ⟨x,y,z,w,h⟩ := stem h hn he (by omega) h2 h3 ht
  apply Almost.listed ha
  rcases Ternary.Nine.cases h with ⟨a,b,c,d,l,f,g,j,H⟩|⟨a,c,j,H⟩
  · exact passive H
  cases s with
  | zero => exact short H hn ht
  | succ s => exact long H hn (by omega)

variable (B : FrameAt s)

def table (i : Fin 18) := law B (rep (s+3) i)

theorem mem {D : Data} (hD : Valid D) : law B D ∈ HilbertModality.X (F s) := by
  have hf : f9 (F s) = true := by simp [f9,F,Ternary.Nine.F,block,List.replicate_succ]
  have ha : Admissible (F s) :=
    admissible_templates (.inl (by simp [FiniteTemplate,finiteTests,hf]))
  obtain ⟨A,hA⟩ := ha.realizable
  obtain ⟨i,hi⟩ := normal hA
  have hm := hi.models (by omega) B hA
  exact mem_of_one _ (by omega) (valid_rep _ i) B (hm.mem_X hA) hD

theorem cover (β) (h : β ∈ HilbertModality.X (F s)) :
    ∃ i, β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨i,hp⟩ := normal ha
  exact ⟨i,(isomorphic_iff_lawOrbit (hp.models (by omega) B ha) hm).mp ⟨AlgEquiv.refl⟩⟩

end FiniteHilbert.Nine
