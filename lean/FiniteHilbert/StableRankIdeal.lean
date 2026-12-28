import FiniteHilbert.PencilActiveBound

/-! Stabilize the full lower ideal and its ambient covers by adjoining inactive variables. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}

def rankIdeal (n b : ℕ) := {x : Classes [1,n,2] | normalRank x ≤ b}

theorem rank_lower (n b : ℕ) : IsLowerSet (rankIdeal n b) :=
  fun _ _ h hx ↦ (normal_mono h).trans hx

theorem rank_singular (n : ℕ) : rankIdeal (n+1) n = SingularPencil.locus (n+1) :=
  Set.ext fun _ ↦ Nat.lt_succ_iff.symm.trans singular_iff_rank.symm

def rankEmbedding (hn : 0 < n) (hm : n ≤ m) (b : ℕ) :
    ↥(rankIdeal n b) ↪o Classes [1,m,2] :=
  OrderEmbedding.ofMapLEIff (fun x ↦ adjoin hn (by decide : 0 < 2) hm x.val)
    (fun _ _ ↦ OrderEmbedding.le_iff_le _)

theorem rank_range (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) :
    Set.range (rankEmbedding hn hm b) = rankIdeal m b := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    change normalRank (adjoin hn (by decide : 0 < 2) hm u.val) ≤ b
    rw [normal_adjoin]
    exact u.property
  intro hx
  have hr : normalRank x ≤ b := hx
  have ha : activeDim x ≤ n := (active_bound x).trans (by omega)
  obtain ⟨u,rfl⟩ := (adjoin_range hn (by decide : 0 < 2) hm x).mpr ha
  rw [normal_adjoin] at hr
  exact ⟨⟨u,hr⟩,rfl⟩

def rankIso (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) :
    rankIdeal n b ≃o rankIdeal m b :=
  (OrderEmbedding.orderIso (f := rankEmbedding hn hm b)).trans
    (OrderIso.setCongr _ _ (rank_range hn hm hb))

theorem rankIso_apply (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) (x : rankIdeal n b) :
    (rankIso hn hm hb x).val = adjoin hn (by decide) hm x.val := rfl

theorem rankIso_arrow (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) (x y : rankIdeal n b) :
    Arrow (rankIso hn hm hb x).val (rankIso hn hm hb y).val ↔ Arrow x.val y.val :=
  adjoin_arrow hn (by decide) hm _ _

end FiniteHilbert.Segre.Kronecker
