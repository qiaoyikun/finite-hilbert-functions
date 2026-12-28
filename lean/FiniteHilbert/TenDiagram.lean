import FiniteHilbert.TenHorizontal
import FiniteHilbert.SmallDiagram

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

open Fixed FiniteHilbert.Ternary

variable {p k m n : ℕ}


variable (B : FrameAt n) (hn : (n+2)%3 ≠ 1)
include hn

theorem body_down (hp : 2 ≤ p) (hu : p ≤ n+3)
    (i j : body.Vertex) (h : j ≤ i) :
    Degenerates (law B (ordinary p i.idx)) (law B (ordinary p j.idx)) :=
  body.down (H := F n) (fun a ↦ law B (ordinary p a))
    (fun a b he ↦ arc B hn (ordinary_valid hp hu _) (body_step hp hu (by omega) a b he)) i j h

theorem last_down (i j : terminal.Vertex) (h : j ≤ i) :
    Degenerates (law B (last (n+3) i.idx)) (law B (last (n+3) j.idx)) :=
  terminal.down (H := F n) (fun a ↦ law B (last (n+3) a))
    (fun a b he ↦ arc B hn (last_valid (by omega) _) (last_step (by omega) a b he)) i j h

theorem down (hp : 2 ≤ p) (he : p+m+1 = n+3) (x y : (layers m).V) (h : y ≤ x) :
    Degenerates (law B (label p m x)) (law B (label p m y)) := by
  induction m generalizing p with
  | zero =>
    change Glue lastStep at x y
    have eq : p+1 = n+3 := by omega
    cases x with
    | upper i =>
      cases y with
      | upper j => exact body_down B hn hp (by omega) i j h
      | lower j =>
        change Degenerates (law B (ordinary p i.idx)) (law B (last (p+1) j.idx))
        apply (vertical B hn hp (by omega) _).trans
        rw [eq,← lastIndex_eq (by omega : 3 ≤ n+3)]
        exact last_down B hn (lastStep.send i) j h
    | lower i =>
      cases y with
      | upper j => exact (Glue.not_back h).elim
      | lower j =>
        change Degenerates (law B (last (p+1) i.idx)) (law B (last (p+1) j.idx))
        rw [eq]
        exact last_down B hn i j h
  | succ m ih =>
    change Glue (join m) at x y
    cases x with
    | upper i =>
      cases y with
      | upper j => exact body_down B hn hp (by omega) i j h
      | lower y =>
        have hv := ih (p := p+1) (by omega) (by omega) ((layers m).first.send i) y h
        rw [label_first] at hv
        exact (vertical B hn hp (by omega) _).trans hv
    | lower x =>
      cases y with
      | upper j => exact (Glue.not_back h).elim
      | lower y => exact ih (p := p+1) (by omega) (by omega) x y h

theorem order_iff (x y : (layers n).V) :
    Degenerates (law B (code n x)) (law B (code n y)) ↔ y ≤ x :=
  ⟨fun h ↦ (code_order n x y).mp (necessary (by omega) (valid n x) (valid n y) h),
    down B hn (p := 2) (by decide) (by omega) x y⟩

/-- The order criterion also applies to arbitrary coefficients in the
two-term chart, without normalization or genericity assumptions. -/
theorem chart_order {D E : Data} (hD : Valid (n+3) D) (hE : Valid (n+3) E) :
    Degenerates (law B D) (law B E) ↔ Below (n+3) D E := by
  refine ⟨necessary (by omega) hD hE,fun h ↦ ?_⟩
  obtain ⟨x,hx⟩ := cover B hn ⟨_,mem D B hD.1⟩
  obtain ⟨y,hy⟩ := cover B hn ⟨_,mem E B hE.1⟩
  have h₁ := same_of_orbit (B := B) (by omega) (valid n x) hD hx
  have h₂ := same_of_orbit (B := B) (by omega) (valid n y) hE hy
  have hc : Below (n+3) (code n x) (code n y) := by
    rw [Below,h₁.1,h₁.2,h₂.1,h₂.2]
    exact h
  exact (Degenerates.of_orbit (lawOrbit_symm hx)).trans
    (((order_iff B hn x y).mpr ((code_order n x y).mp hc)).trans (.of_orbit hy))

def diagram (n : ℕ) (hn : (n+2)%3 ≠ 1) : (layers n).V ≃o Classes (F n) :=
  let B := (basis n).some
  labelIso (table B) (cover B hn) (order_iff B hn)

end FiniteHilbert.Ten
