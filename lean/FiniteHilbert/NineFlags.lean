import FiniteHilbert.NineClosed
import FiniteHilbert.NineCodes

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

structure Flags where
  passive : Prop
  res : Prop
  prop : Prop
  rank : Prop
  mix : Prop
  det : Prop
  null : Prop
  empty : Prop
  aligned : Prop
  tangent : Prop
  special : Prop

def Flags.implies (P Q : Flags) : Prop :=
  (P.passive → Q.passive) ∧
  (P.res → Q.res) ∧
  (P.prop → Q.prop) ∧
  (P.rank → Q.rank) ∧
  (P.mix → Q.mix) ∧
  (P.det → Q.det) ∧
  (P.null → Q.null) ∧
  (P.empty → Q.empty) ∧
  (P.aligned → Q.aligned) ∧
  (P.tangent → Q.tangent) ∧
  (P.special → Q.special)

def flags (e : ℕ) (D : Data) : Flags :=
  ⟨D.p = 0,
    D.p = 0 ∧ D.res = 0,
    D.p = 0 ∧ D.Proportional,
    D.p = 0 ∧ D.Δ = 0,
    D.p = 0 ∧ D.Δ = 0 ∧ D.mix = 0,
    D.p = 0 ∧ D.Δ = 0 ∧ D.mix = 0 ∧ D.δ = 0,
    D.p = 0 ∧ D.Null,
    D.p = 0 ∧ D.Empty,
    D.Aligned,D.Tangent,Special e D⟩

theorem necessary_flags {e m : ℕ} (B : BasisAt e m) {D E : Data}
    (he : 3 ≤ e) (hD : Valid D) (hE : Valid E) (h : Degenerates (law B D) (law B E)) :
    (flags e D).implies (flags e E) := by
  by_cases hp : D.p = 0
  · obtain ⟨hq,t⟩ := transfer_passive B he hD hE h hp
    exact ⟨fun _ ↦ hq,fun ⟨_,a⟩ ↦ ⟨hq,t.res a⟩,fun ⟨_,a⟩ ↦ ⟨hq,t.prop a⟩,
      fun ⟨_,a⟩ ↦ ⟨hq,t.rank a⟩,fun ⟨_,a,b⟩ ↦ ⟨hq,t.rank a,t.mix a b⟩,
      fun ⟨_,a,b,c⟩ ↦ ⟨hq,t.rank a,t.mix a b,t.det a b c⟩,
      fun ⟨_,a⟩ ↦ ⟨hq,t.null a⟩,fun ⟨_,a⟩ ↦ ⟨hq,t.empty a⟩,t.aligned,t.tangent,
      fun a ↦ (special_passive hq).mpr (t.null ((special_passive hp).mp a))⟩
  obtain ⟨ha,ht,hs⟩ := transfer_active B he hD hE h hp
  simp only [Flags.implies,flags,hp,false_and,false_implies,true_and]
  exact ⟨fun _ ↦ ha,ht,hs⟩

/-- Closed tests in the order R₂, R₁, R₀, A₂, A₁, A₀, Cg, C₀, S₁, S₀, D₁. -/
def signature (i : Fin 18) : Flags :=
  ⟨i ∈ [0,2,3,6,7,8,10,11,12,13,14,15,16,17],
    i ∈ [2,6,7,10,11,12,13,14,15,16,17],
    i ∈ [6,10,11,13,14,15,16,17],
    i ∈ [3,7,8,10,11,12,13,14,15,16,17],
    i ∈ [7,10,11,12,13,14,15,16,17],
    i ∈ [10,13,14,16,17],
    i ∈ [11,13,15,16,17],
    i ∈ [17],
    i ∈ [1,4,5,8,9,11,12,13,14,15,16,17],
    i ∈ [5,9,12,14,15,16,17],
    i ∈ [4,9,11,13,15,16,17]⟩

set_option maxHeartbeats 3000000 in
theorem flags_rep (e : ℕ) (i : Fin 18) : flags e (rep e i) = signature i := by
  fin_cases i <;> simp +decide [rep,signature] <;> norm_num [flags,Data.Empty,Data.Tangent,Data.Aligned,Data.Null,Data.Proportional,Data.res,Data.mix,Data.δ,Data.Δ,Data.perp,Special] <;>
    by_cases he : e = 3 <;> norm_num [double,he]

end FiniteHilbert.Nine
