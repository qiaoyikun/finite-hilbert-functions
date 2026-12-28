import FiniteHilbert.SmallOrder

/-!
# The fixed diagrams

The names follow Sections 4–6. Indices start at zero. Each row of `children`
gives the immediate specializations of the vertex with that index.
All the order and reduction certificates are checked by reduction in Lean.
-/

namespace FiniteHilbert.Fixed

set_option maxHeartbeats 2000000

/-- F6. -/
def f6 : SmallOrder 5 where
  name := !["z(z-1)", "z²", "z", "1", "0"]
  below := ![[1, 2, 3, 4], [3, 4], [3, 4], [4], []]
  children := ![[1, 2], [3], [3], [4], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f6_covers : coverCount f6.Vertex = 5 := by
  rw [f6.covers]
  decide

theorem f6_bottom : ∀ x, f6.enum 4 ≤ x := f6.isBottom _ (by decide)

theorem f6_top : ∀ x, x ≤ f6.enum 0 := f6.isTop _ (by decide)

/-- F7. -/
def f7short : SmallOrder 13 where
  name := !["O*", "C*", "R*", "O+", "C+", "R+", "O0", "D*", "C0", "R0", "Dw", "Dv", "D0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [4, 7, 8, 10, 11, 12],
      [5, 7, 9, 10, 11, 12], [4, 5, 6, 8, 9, 10, 11, 12], [8, 10, 11, 12],
      [9, 10, 11, 12], [8, 9, 10, 11, 12], [10, 11, 12], [11, 12], [11, 12],
      [11, 12], [12], []]
  children := ![[1, 2, 3], [4, 7], [5, 7], [4, 5, 6], [8, 10], [9, 10], [8, 9, 10], [10], [11],
      [11], [11], [12], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f7short_covers : coverCount f7short.Vertex = 22 := by
  rw [f7short.covers]
  decide

theorem f7short_bottom : ∀ x, f7short.enum 12 ≤ x := f7short.isBottom _ (by decide)

theorem f7short_top : ∀ x, x ≤ f7short.enum 0 := f7short.isTop _ (by decide)

/-- F7. -/
def f7long : SmallOrder 14 where
  name := !["O*", "C*", "R*", "O+", "C+", "R+", "O0", "D*", "C0", "R0", "Dw", "D'", "Dv",
      "D0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [4, 7, 8, 10, 11, 12, 13],
      [5, 7, 9, 10, 11, 12, 13], [4, 5, 6, 8, 9, 10, 12, 13], [8, 10, 12, 13],
      [9, 10, 12, 13], [8, 9, 10, 12, 13], [10, 11, 12, 13], [12, 13], [12, 13],
      [12, 13], [12, 13], [13], []]
  children := ![[1, 2, 3], [4, 7], [5, 7], [4, 5, 6], [8, 10], [9, 10], [8, 9, 10], [10, 11],
      [12], [12], [12], [12], [13], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f7long_covers : coverCount f7long.Vertex = 24 := by
  rw [f7long.covers]
  decide

theorem f7long_bottom : ∀ x, f7long.enum 13 ≤ x := f7long.isBottom _ (by decide)

theorem f7long_top : ∀ x, x ≤ f7long.enum 0 := f7long.isTop _ (by decide)

/-- F8. -/
def f8_1 : SmallOrder 3 where
  name := !["S", "D4", "T4"]
  below := ![[1, 2], [2], []]
  children := ![[1], [2], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_1_covers : coverCount f8_1.Vertex = 2 := by
  rw [f8_1.covers]
  decide

theorem f8_1_bottom : ∀ x, f8_1.enum 2 ≤ x := f8_1.isBottom _ (by decide)

theorem f8_1_top : ∀ x, x ≤ f8_1.enum 0 := f8_1.isTop _ (by decide)

/-- F8. -/
def f8_2 : SmallOrder 6 where
  name := !["S", "D4", "D5", "T4", "T5", "T6"]
  below := ![[1, 2, 3, 4, 5], [2, 3, 4, 5], [4, 5], [4, 5], [5], []]
  children := ![[1], [2, 3], [4], [4], [5], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_2_covers : coverCount f8_2.Vertex = 6 := by
  rw [f8_2.covers]
  decide

theorem f8_2_bottom : ∀ x, f8_2.enum 5 ≤ x := f8_2.isBottom _ (by decide)

theorem f8_2_top : ∀ x, x ≤ f8_2.enum 0 := f8_2.isTop _ (by decide)

/-- F8. -/
def f8_3 : SmallOrder 9 where
  name := !["S", "D4", "D5", "T4", "D6", "T5", "T6", "T7", "T8"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8], [4, 5, 6, 7, 8], [5, 6, 7, 8],
      [6, 7, 8], [6, 7, 8], [7, 8], [8], []]
  children := ![[1], [2, 3], [4, 5], [5], [6], [6], [7], [8], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f8_3_covers : coverCount f8_3.Vertex = 10 := by
  rw [f8_3.covers]
  decide

theorem f8_3_bottom : ∀ x, f8_3.enum 8 ≤ x := f8_3.isBottom _ (by decide)

theorem f8_3_top : ∀ x, x ≤ f8_3.enum 0 := f8_3.isTop _ (by decide)

/-- F9 with no final ones, also F11a. -/
def pencils : SmallOrder 8 where
  name := !["O1", "O2", "O3", "O4", "O5", "O7", "O6", "O8"]
  below := ![[1, 2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7], [4, 6, 7], [4, 5, 6, 7], [6, 7], [7],
      [7], []]
  children := ![[1], [2, 3], [4], [4, 5], [6], [7], [7], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem pencils_covers : coverCount pencils.Vertex = 9 := by
  rw [pencils.covers]
  decide

theorem pencils_bottom : ∀ x, pencils.enum 7 ≤ x := pencils.isBottom _ (by decide)

theorem pencils_top : ∀ x, x ≤ pencils.enum 0 := pencils.isTop _ (by decide)

/-- F9. -/
def f9tail : SmallOrder 18 where
  name := !["R2", "S1", "R1", "A2", "D1", "S0", "R0", "A1", "B2", "D0", "A0", "Cg", "B1",
      "Ch", "B0", "Ct", "Ca", "C0"]
  below := ![[2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17],
      [4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17],
      [6, 7, 10, 11, 12, 13, 14, 15, 16, 17],
      [7, 8, 10, 11, 12, 13, 14, 15, 16, 17], [9, 11, 13, 15, 16, 17],
      [9, 12, 14, 15, 16, 17], [10, 11, 13, 14, 15, 16, 17],
      [10, 11, 12, 13, 14, 15, 16, 17], [11, 12, 13, 14, 15, 16, 17], [15, 16, 17],
      [13, 14, 16, 17], [13, 15, 16, 17], [14, 15, 16, 17], [16, 17], [16, 17],
      [16, 17], [17], []]
  children := ![[2, 3], [4, 5, 8], [6, 7], [7, 8], [9, 11], [9, 12], [10, 11], [10, 11, 12],
      [11, 12], [15], [13, 14], [13, 15], [14, 15], [16], [16], [16], [17], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f9tail_covers : coverCount f9tail.Vertex = 31 := by
  rw [f9tail.covers]
  decide

theorem f9tail_bottom : ∀ x, f9tail.enum 17 ≤ x := f9tail.isBottom _ (by decide)

theorem f9tail_maxima : Nat.card {x : f9tail.Vertex // IsMax x} = 2 :=
  f9tail.twoMax 0 1 (by decide) (by decide)

/-- F10, an ordinary layer. -/
def body : SmallOrder 6 where
  name := !["22", "21", "20", "11", "10", "00"]
  below := ![[1, 2, 3, 4, 5], [2, 3, 4, 5], [4, 5], [4, 5], [5], []]
  children := ![[1], [2, 3], [4], [4], [5], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem body_covers : coverCount body.Vertex = 6 := by
  rw [body.covers]
  decide

theorem body_bottom : ∀ x, body.enum 5 ≤ x := body.isBottom _ (by decide)

theorem body_top : ∀ x, x ≤ body.enum 0 := body.isTop _ (by decide)

/-- F10, the last layer. -/
def terminal : SmallOrder 10 where
  name := !["22+", "21", "22-", "20+", "11", "10+", "20-", "00+", "10-", "00-"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 9],
      [5, 6, 7, 8, 9], [5, 7, 8, 9], [7, 8, 9], [8, 9], [9], [9], []]
  children := ![[1, 2], [3, 4], [3], [5, 6], [5], [7, 8], [8], [9], [9], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem terminal_covers : coverCount terminal.Vertex = 13 := by
  rw [terminal.covers]
  decide

theorem terminal_bottom : ∀ x, terminal.enum 9 ≤ x := terminal.isBottom _ (by decide)

theorem terminal_top : ∀ x, x ≤ terminal.enum 0 := terminal.isTop _ (by decide)

/-- F12. -/
def f12 : SmallOrder 10 where
  name := !["S1", "S0", "D1", "D0", "T2", "T1", "T0", "O2", "O1", "O0"]
  below := ![[1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9], [3, 4, 5, 6, 7, 8, 9],
      [5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [6, 7, 8, 9], [8, 9], [8, 9], [9], []]
  children := ![[1, 2], [3, 4], [3, 4], [5], [5], [6, 7], [8], [8], [9], []]
  sorted := by decide
  trans := by decide
  reduction := by decide
  distinct := by decide

theorem f12_covers : coverCount f12.Vertex = 13 := by
  rw [f12.covers]
  decide

theorem f12_bottom : ∀ x, f12.enum 9 ≤ x := f12.isBottom _ (by decide)

theorem f12_top : ∀ x, x ≤ f12.enum 0 := f12.isTop _ (by decide)

end FiniteHilbert.Fixed
