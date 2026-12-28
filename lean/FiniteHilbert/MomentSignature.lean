import FiniteHilbert.MomentProjection

/-! A finite invariant of a binary form. Build each row only once. -/
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {d n j : ℕ}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}
variable {S T : System d K} {U : System d L} {H : HilbertModality.HF}

abbrev Grid (K : Type*) := List (List K)

def System.signature (S : System d K) : Grid K :=
  let f := S.vectors
  List.ofFn fun t : Fin (d*(d-1)+1) ↦
    let a := S.image (project d f t)
    List.ofFn fun j : Fin (d+1) ↦ Dense.get a j

def send {α β : Type*} (f : α → β) (a : Grid α) : Grid β := a.map (List.map f)

theorem signature_eq (S : System d K) :
    S.signature = List.ofFn fun t : Fin (d*(d-1)+1) ↦
      List.ofFn fun j : Fin (d+1) ↦ S.data t j := rfl

theorem send_eq (S : System d K) (φ : K →+* ℂ) :
    send φ S.signature = List.ofFn fun t : Fin (d*(d-1)+1) ↦
      List.ofFn fun j : Fin (d+1) ↦ φ (S.data t j) := by
  simp [send,signature_eq,List.map_ofFn,Function.comp_def]

theorem send_iff (S : System d K) (U : System d L) :
    send φ S.signature = send ψ U.signature ↔
      ∀ a ≤ d*(d-1), ∀ j ≤ d, φ (S.data a j) = ψ (U.data a j) := by
  rw [send_eq,send_eq,List.ofFn_inj,funext_iff]
  simp only [List.ofFn_inj,funext_iff]
  exact ⟨fun h a ha j hj ↦ h ⟨a,Nat.lt_succ_of_le ha⟩ ⟨j,Nat.lt_succ_of_le hj⟩,
    fun h a j ↦ h _ (Nat.le_of_lt_succ a.isLt) _ (Nat.le_of_lt_succ j.isLt)⟩

theorem Represents.signature (h : Represents φ S u) (g : Represents ψ U v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    send φ S.signature = send ψ U.signature ↔ D.map (-u) = D.map (-v) :=
  (send_iff S U).trans (h.complete g D hd)


omit [DecidableEq K] in
theorem send_injective (φ : K →+* ℂ) : Function.Injective (send φ) :=
  List.map_injective_iff.mpr (List.map_injective_iff.mpr φ.injective)

theorem Represents.equal (h : Represents φ S u) (g : Represents φ T v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    S.signature = T.signature ↔ D.map (-u) = D.map (-v) :=
  (send_injective φ).eq_iff.symm.trans (h.signature g D hd)

def entries (a : Grid ℂ) : Set ℂ := {z | z ∈ a.flatten}

theorem finite_entries (a : Grid ℂ) : (entries a).Finite := a.flatten.finite_toSet

omit [DecidableEq K] in
theorem conjugate_iff (φ : K →+* ℂ) (σ : ℂ ≃+* ℂ) (a : Grid K) :
    send (σ.toRingHom.comp φ) a = send φ a ↔
      ∀ z ∈ entries (send φ a), σ z = z := by
  simp only [send,List.map_inj_left,RingHom.comp_apply,RingEquiv.coe_toRingHom]
  constructor
  · intro h z hz
    obtain ⟨r,hr,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact h s hs b hb
  intro h s hs b hb
  exact h _ (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

end FiniteHilbert.Moments
