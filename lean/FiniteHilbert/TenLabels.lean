import FiniteHilbert.TenFlags

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

open Fixed FiniteHilbert.Ternary

variable {p k m n : ℕ}


def join (n : ℕ) : Link body.Vertex (layers n).V := (layers n).first

def label (p : ℕ) : (n : ℕ) → (layers n).V → Data
  | 0 => fun (x : Glue lastStep) ↦ match x with
    | .upper i => ordinary p i.idx
    | .lower j => last (p+1) j.idx
  | n+1 => fun (x : Glue (join n)) ↦ match x with
    | .upper i => ordinary p i.idx
    | .lower y => label (p+1) n y

theorem label_first (p n : ℕ) (i : body.Vertex) :
    label p n ((layers n).first.send i) = ordinary p i.idx := by cases n <;> rfl

theorem label_p (p n : ℕ) (x : (layers n).V) : p ≤ (label p n x).p := by
  induction n generalizing p with
  | zero =>
    change Glue lastStep at x
    cases x with
    | upper i => exact (ordinary_p _ _).ge
    | lower j =>
      change p ≤ (last (p+1) j.idx).p
      simp
  | succ n ih =>
    change Glue (join n) at x
    cases x with
    | upper i => exact (ordinary_p _ _).ge
    | lower y => exact (Nat.le_succ _).trans (ih (p+1) y)

theorem label_valid (hp : 2 ≤ p) (he : p+n+1=k) (x : (layers n).V) :
    Valid k (label p n x) := by
  induction n generalizing p with
  | zero =>
    change Glue lastStep at x
    cases x with
    | upper i => exact ordinary_valid hp (by omega) i.idx
    | lower j =>
      change Valid k (last (p+1) j.idx)
      rw [show p+1 = k by omega]
      exact last_valid (by omega) _
  | succ n ih =>
    change Glue (join n) at x
    cases x with
    | upper i => exact ordinary_valid hp (by omega) i.idx
    | lower y => exact ih (p := p+1) (by omega) (by omega) y

theorem same_row (hk : 3 ≤ k) (p : ℕ) (i j : body.Vertex) :
    Below k (ordinary p i.idx) (ordinary p j.idx) ↔ j ≤ i := by
  rw [Below,flags_ordinary hk,flags_ordinary hk,ordinary_p,ordinary_p,body_order]
  exact and_iff_right le_rfl

theorem label_order (hp : 2 ≤ p) (he : p+n+1=k) (x y : (layers n).V) :
    Below k (label p n x) (label p n y) ↔ y ≤ x := by
  have hk : 3 ≤ k := by omega
  induction n generalizing p with
  | zero =>
    change Glue lastStep at x y
    have eq : p+1=k := by omega
    cases x with
    | upper i =>
      cases y with
      | upper j => exact same_row hk p i j
      | lower j =>
        change Below k (ordinary p i.idx) (last (p+1) j.idx) ↔ j ≤ lastStep.send i
        rw [eq,Below,flags_last hk,flags_ordinary hk,last_p,ordinary_p,sig_order]
        exact and_iff_right (by omega)
    | lower i =>
      cases y with
      | upper j =>
        change Below k (last (p+1) i.idx) (ordinary p j.idx) ↔ False
        simp [Below]
      | lower j =>
        change Below k (last (p+1) i.idx) (last (p+1) j.idx) ↔ j ≤ i
        rw [eq,Below,flags_last hk,flags_last hk,last_p,last_p,sig_order]
        exact and_iff_right le_rfl
  | succ n ih =>
    change Glue (join n) at x y
    cases x with
    | upper i =>
      cases y with
      | upper j => exact same_row hk p i j
      | lower y =>
        change Below k (ordinary p i.idx) (label (p+1) n y) ↔ y ≤ (layers n).first.send i
        refine Iff.trans ?_ (ih (p := p+1) (by omega) (by omega) ((layers n).first.send i) y)
        rw [label_first,Below,Below,
          flags_ordinary hk,flags_ordinary hk,ordinary_p,ordinary_p]
        have hy := label_p (p+1) n y
        rw [and_iff_right (by omega : p ≤ (label (p+1) n y).p),and_iff_right hy]
    | lower x =>
      cases y with
      | upper j =>
        change Below k (label (p+1) n x) (ordinary p j.idx) ↔ False
        have hx := label_p (p+1) n x
        rw [Below,ordinary_p]
        exact iff_false_intro (fun h ↦ (Nat.not_succ_le_self p) (hx.trans h.1))
      | lower y => exact ih (p := p+1) (by omega) (by omega) x y

abbrev code (n : ℕ) := label 2 n

theorem valid (n : ℕ) (x : (layers n).V) : Valid (n+3) (code n x) :=
  label_valid (by decide) (by omega) x

theorem code_order (n : ℕ) (x y : (layers n).V) :
    Below (n+3) (code n x) (code n y) ↔ y ≤ x := label_order (by decide) (by omega) x y

end FiniteHilbert.Ten
