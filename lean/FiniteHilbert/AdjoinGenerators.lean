import FiniteHilbert.SplitGenerators

/-! Adding zero rows and columns embeds the actual specialization order. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem rank_pull {f : Vec m →ₗ[ℂ] Vec n} (hf : Function.Surjective f) :
    finrank ℂ (LinearMap.range (tensor (pull A f LinearMap.id))) =
    finrank ℂ (LinearMap.range (tensor A)) := by
  let F := (tensor A).comp f
  have hk : LinearMap.ker (tensor (pull A f LinearMap.id)) = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨z,rfl⟩ := hf y
      have hz := DFunLike.congr_fun h z
      rw [tensor_pull] at hz
      exact hz
    intro h
    refine LinearMap.ext fun y ↦ ?_
    rw [tensor_pull]
    exact DFunLike.congr_fun h (f y)
  have he := (tensor (pull A f LinearMap.id)).finrank_range_add_finrank_ker
  rw [hk,← F.finrank_range_add_finrank_ker] at he
  have hr : LinearMap.range F = LinearMap.range (tensor A) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)
  rw [hr] at he
  exact Nat.add_right_cancel he

def Adds (a : Classes [1,n,q]) (b : Classes [1,m,q]) :=
  ∃ (A : Projection n q) (B : Projection m q), law A ∈ orbit a ∧ law B ∈ orbit b ∧ Mutual A B

theorem Adds.any {c : Classes [1,m,q]} {B : Projection m q} (h : Adds a c)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit c) : Mutual A B := by
  obtain ⟨P,Q,hP,hQ,hpq⟩ := h
  exact ⟨((le_restricts ha hP).mp le_rfl).trans
    (hpq.forward.trans ((le_restricts hQ hb).mp le_rfl)),
    ((le_restricts hb hQ).mp le_rfl).trans
      (hpq.backward.trans ((le_restricts hP ha).mp le_rfl))⟩

theorem Adds.compare {u v : Classes [1,m,q]} (h : Adds a u) (k : Adds b v) :
    u ≤ v ↔ a ≤ b := by
  obtain ⟨A,U,ha,hu,h₁⟩ := h
  obtain ⟨B,V,hb,hv,h₂⟩ := k
  rw [le_restricts hv hu,le_restricts hb ha]
  exact ⟨fun t ↦ h₂.forward.trans (t.trans h₁.backward),
    fun t ↦ h₂.backward.trans (t.trans h₁.forward)⟩

theorem extend_exists (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (a : Classes [1,n,q]) :
    ∃ b : Classes [1,m,q], Adds a b ∧ activeDim b = activeDim a := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  obtain ⟨f,u,h⟩ := split_over (show finrank ℂ (Vec n) ≤ finrank ℂ (Vec m)
    by simpa [Vec] using hm)
  let z : Locus [1,m,q] := ⟨law (pull A f LinearMap.id),
    mem (hn.trans_le hm) hq (split_surj (surj_of_orbit ha) h)⟩
  have hb : law (pull A f LinearMap.id) ∈ orbit (ofLaw z) := law_in_orbit z
  refine ⟨ofLaw z,⟨A,_,ha,hb,split_mutual A h⟩,?_⟩
  rw [active_rank hb,active_rank ha]
  exact rank_pull (show Function.Surjective f from fun x ↦ ⟨_,h x⟩)

def adjoin (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) :
    Classes [1,n,q] ↪o Classes [1,m,q] :=
  OrderEmbedding.ofMapLEIff (fun a ↦ (extend_exists hn hq hm a).choose) fun a b ↦
    (extend_exists hn hq hm a).choose_spec.1.compare (extend_exists hn hq hm b).choose_spec.1

theorem adjoin_spec (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (a : Classes [1,n,q]) :
    Adds a (adjoin hn hq hm a) ∧ activeDim (adjoin hn hq hm a) = activeDim a :=
  (extend_exists hn hq hm a).choose_spec

end FiniteHilbert.SymSq
