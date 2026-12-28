import FiniteHilbert.EightRoot

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

structure Flags where
  repeated : Prop
  triple : Prop
  quartic : Prop
  fifth : Prop
  double : Prop
  tail : Prop
  tip : Prop

def Flags.implies (P Q : Flags) :=
  (P.repeated → Q.repeated) ∧ (P.triple → Q.triple) ∧ (P.quartic → Q.quartic) ∧
    (P.fifth → Q.fifth) ∧ (P.double → Q.double) ∧ (P.tail → Q.tail) ∧ (P.tip → Q.tip)

def flags (e : ℕ) (D : Coeff) : Flags :=
  ⟨Marked D, Marked D ∧ D.p = 0, 4 ≤ e ∧ Flat D,
    5 ≤ e ∧ Flat D ∧ D.b^2 = 4*D.p*D.c, 4 ≤ e ∧ Flat D ∧ D.p = 0 ∧ D.b = 0,
    5 ≤ e ∧ Flat D ∧ D.p = 0 ∧ D.b = 0 ∧ D.c = 0,
    5 ≤ e ∧ Flat D ∧ D.p = 0 ∧ D.b = 0 ∧ D.c = 0 ∧ D.k^2+3*D.d = 0⟩

/-- Representatives and arcs have vanishing k, j and r. The remaining
leading factor is either double at zero or has three distinct roots. -/
def Chart (D : Coeff) := D.k = 0 ∧ D.j = 0 ∧ D.r = 0 ∧ (D.q = 0 ∨ D.p^2+4*D.q ≠ 0)

variable {e m : ℕ} (B : Frame e m) {D E : Coeff}

theorem normal_flags {u v} (he : 3 ≤ e) (h : Normal B D E u v)
    (hD : Chart D) : (flags e D).implies (flags e E) := by
  refine ⟨h.leading he, fun ⟨d,p⟩ ↦ ⟨h.leading he d,h.triple he d p⟩,
    fun ⟨e4,d⟩ ↦ ⟨e4,h.flat e4 d⟩,fun ⟨e5,d,hd⟩ ↦
    ⟨e5,h.flat (by omega) d,h.discr e5 d hd⟩,?_,?_,?_⟩
  · rintro ⟨e4,d,p,b⟩
    exact ⟨e4,h.flat e4 d,h.triple he d.1 p,h.b_zero e4 d p b⟩
  · rintro ⟨e5,d,p,b,c⟩
    exact ⟨e5,h.flat (by omega) d,h.triple he d.1 p,h.b_zero (by omega) d p b,h.c_zero e5 d p b c⟩
  rintro ⟨e5,d,p,b,c,t⟩
  have hd : D.d = 0 := by simpa [hD.1] using t
  exact ⟨e5,h.flat (by omega) d,h.triple he d.1 p,h.b_zero (by omega) d p b,h.c_zero e5 d p b c,
    h.last e5 ⟨d,p,b,hD.1,c,hd,hD.2.1⟩⟩

theorem seen_flags (he : 3 ≤ e) (hD : Chart D) (hd : Marked D) (h : Seen B D E) :
    ∃ t, Marked (center E t) ∧ (flags e D).implies (flags e (center E t)) := by
  rcases h with h|⟨t,u,v,h⟩
  · obtain ⟨d,p,b,k,c,f,j⟩ := h
    refine ⟨0,?_⟩
    rw [center_zero]
    simp [Flags.implies,flags,d.1.1,d.1.2,d.2,Marked,Flat,p,b,k,c,f]
    tauto
  exact ⟨t,h.leading he hd,normal_flags B he h hD⟩

theorem necessary_flags (he : 3 ≤ e) (hu : e ≤ 5) (hD : Chart D) (hE : Chart E)
    (h : Degenerates (law B D) (law B E)) : (flags e D).implies (flags e E) := by
  by_cases hd : Marked D
  swap
  · simp [Flags.implies,flags,Flat,hd]
  obtain ⟨S,hS,heq,hl⟩ := lift B he hu hd E
  have hv (z) (hz : z ∈ lawOrbit (law B D)) := seen_flags B he hD hd (hl z hz)
  have hm : Marked (S (law B E)) := hS.marked h
    (fun z hz ↦ (hv z hz).imp fun _ hh ↦ hh.1)
    (by rw [heq];exact hE.2.2.1) (by rw [heq];exact hE.2.2.2)
  have hM : Marked E := heq ▸ hm
  have hp (p : D.p = 0) : E.p = 0 := by
    have hh := hS.cp.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
      ⟨H.1,(H.2.2.1 ⟨hd,p⟩).2⟩)
    rwa [heq,center_zero] at hh
  have hf (e4 : 4 ≤ e) (d : Flat D) : Flat E := by
    have hh := hS.ca.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
      ⟨H.1,(H.2.2.2.1 ⟨e4,d⟩).2.2⟩)
    rw [heq,center_zero] at hh
    exact ⟨hM,hh⟩
  have hb (e4 : 4 ≤ e) (d : Flat D) (p : D.p = 0) (b : D.b = 0) : E.b = 0 := by
    have hh := hS.cb.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
      ⟨H.1,(H.2.2.2.2.2.1 ⟨e4,d,p,b⟩).2.2.2⟩)
    rwa [heq,center_zero] at hh
  have hc (e5 : 5 ≤ e) (d : Flat D) (p : D.p = 0) (b : D.b = 0) (c : D.c = 0) : E.c = 0 := by
    have hh := hS.cc.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
      ⟨H.1,(H.2.2.2.2.2.2.1 ⟨e5,d,p,b,c⟩).2.2.2.2⟩)
    rwa [heq,center_zero] at hh
  refine ⟨fun _ ↦ hM,fun ⟨_,p⟩ ↦ ⟨hM,hp p⟩,fun ⟨e4,d⟩ ↦ ⟨e4,hf e4 d⟩,?_,
    fun ⟨e4,d,p,b⟩ ↦ ⟨e4,hf e4 d,hp p,hb e4 d p b⟩,?_,?_⟩
  · rintro ⟨e5,d,l⟩
    have hh := hS.delta.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
      ⟨H.1,sub_eq_zero.mpr (H.2.2.2.2.1 ⟨e5,d,l⟩).2.2⟩)
    rw [heq,center_zero] at hh
    exact ⟨e5,hf (by omega) d,sub_eq_zero.mp hh⟩
  · rintro ⟨e5,d,p,b,c⟩
    exact ⟨e5,hf (by omega) d,hp p,hb (by omega) d p b,hc e5 d p b c⟩
  rintro ⟨e5,d,p,b,c,t⟩
  have hh := hS.tip.transfer hS h hm (fun z hz ↦ (hv z hz).imp fun _ H ↦
    ⟨H.1,(H.2.2.2.2.2.2.2 ⟨e5,d,p,b,c,t⟩).2.2.2.2.2⟩)
  rw [heq,center_zero] at hh
  exact ⟨e5,hf (by omega) d,hp p,hb (by omega) d p b,hc e5 d p b c,hh⟩

end FiniteHilbert.Eight
