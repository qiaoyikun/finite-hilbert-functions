import FiniteHilbert.MarkedPacket

/-! A single recovered mark suffices to compare the two unmarked classes. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d n k j t : ℕ} {u v : Fin d → ℂ} {z : ℂ} {i : Fin d}

variable {b : ℕ} {H : HilbertModality.HF}

def First (u : Fin d → ℂ) (t : ℕ) :=
  Separates u t ∧ ∀ b < t, ¬ Separates u b

theorem first_unique (ht : First u t) (hb : First u b) : t = b := by
  exact Nat.le_antisymm (le_of_not_gt (fun h ↦ ht.2 _ h hb.1))
    (le_of_not_gt (fun h ↦ hb.2 _ h ht.1))

theorem signals_invariant (D : BinaryForms.Diagram H d) (h : D.map u = D.map v) :
    signals u = signals v := by
  have aux : ∀ x y, D.map x = D.map y → signals x ⊆ signals y := by
    intro x y hxy p hp
    obtain ⟨i,rfl⟩ := mem_signals.mp hp
    obtain ⟨j,hj⟩ := (Marked.compare D i).mp hxy
    exact mem_signals.mpr ⟨j,signal_iff.mpr hj.symm⟩
  exact Finset.Subset.antisymm (aux _ _ h) (aux _ _ h.symm)

theorem first_invariant (D : BinaryForms.Diagram H d) (h : D.map u = D.map v)
    (ht : First u t) (hb : First v b) : t = b := by
  apply first_unique ht
  simp only [First,Separates,signals_invariant D h]
  exact hb

theorem traces_invariant (D : BinaryForms.Diagram H d) (h : D.map u = D.map v)
    (t : ℕ) : traces u t = traces v t := by
  obtain ⟨σ,hs⟩ := (D.same u v).mp h
  funext k j
  unfold traces mixed
  rw [← Equiv.sum_comp σ (fun l ↦ sample v t l ^ k * weight v j l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := signal_iff.mpr (Marked.vector_match σ hs i)
  cases j <;> simp [sample,weight,he]

theorem packet_invariant (D : BinaryForms.Diagram H d) (h : D.map u = D.map v)
    (t : ℕ) : packet u t = packet v t := by
  simp only [packet,rootsAt,support_sample,signals_invariant D h,traces_invariant D h]

theorem packet_complete (D : BinaryForms.Diagram H d) (hd : 0 < d)
    (ht : First u t) (hb : First v b) : packet u t = packet v b ↔ D.map u = D.map v := by
  constructor
  · intro he
    let i : Fin d := ⟨0,hd⟩
    have hr := (value_packet u t (sample u t i)).mpr ⟨i,rfl⟩
    rw [he] at hr
    obtain ⟨j,hj,_⟩ := (packet_root hb.1 hr).2
    rw [← he,packet_read ht.1] at hj
    exact (Marked.compare D i).mpr ⟨j,hj⟩
  intro h
  rw [first_invariant D h ht hb,packet_invariant D h]

end FiniteHilbert.Moments
