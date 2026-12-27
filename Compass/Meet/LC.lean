import Compass.Meet.LL

/-!
# A line and a circle: the square root made explicit

Story: `Compass`.

A line `a x + b y = c` meets a circle in the points
`centre + (a e − b δ, b e + a δ) / (a² + b²)`, where `e = c − a·centre.x − b·centre.y` and `δ` is
**a square root of the discriminant** `disc = r² (a² + b²) − e²`. The two crossings are `δ` and
`−δ`; the field need not know which is "left". Choosing a root is an input, never a function.

* `Line.offset`, `disc`, `meetLC`: the formula, with `δ` as an argument.
* `on_line_meetLC`, `on_circle_meetLC_iff`: it is on the line, and on the circle exactly when
  `δ² = disc`.
* `cross`, `cross_sq`, `eq_meetLC`, `on_line_circle_iff`: **completeness**: every common point is
  `meetLC` of the root `cross L C p`, so the crossings are exactly the `meetLC L C δ` with
  `δ² = disc`.
* `col_meetLC`: all `meetLC L C δ` lie on one line (it is affine in `δ`).
* `meetLC_map`, `disc_map`: they commute with field maps, which move `δ` to `f δ`.
-/

namespace Compass

variable {K L : Type*} [Field K] [Field L]

/-- `c − a·o.x − b·o.y`: how far `o` is from the line, scaled by `a² + b²`. -/
def Line.offset (M : Line K) (o : Point K) : K := M.c - M.a * o.x - M.b * o.y

/-- The discriminant of a line and a circle. -/
def disc (M : Line K) (C : Circle K) : K := C.r2 * M.norm2 - Line.offset M C.center ^ 2

/-- The crossing of a line and a circle chosen by the root `δ` of `disc`. -/
def meetLC (M : Line K) (C : Circle K) (δ : K) : Point K :=
  ⟨C.center.x + (M.a * Line.offset M C.center - M.b * δ) / M.norm2,
   C.center.y + (M.b * Line.offset M C.center + M.a * δ) / M.norm2⟩

/-- The root that names a point `p` of the line, seen from the circle's centre. -/
def cross (M : Line K) (C : Circle K) (p : Point K) : K :=
  M.a * (p.y - C.center.y) - M.b * (p.x - C.center.x)

variable {M : Line K} {C : Circle K}

theorem on_line_meetLC (hN : M.norm2 ≠ 0) (δ : K) : M.On (meetLC M C δ) := by
  simp only [Line.On, meetLC, Line.offset, Line.norm2] at *
  field_simp
  ring

theorem on_circle_meetLC_iff (hN : M.norm2 ≠ 0) (δ : K) :
    C.On (meetLC M C δ) ↔ δ ^ 2 = disc M C := by
  have key : dist2 C.center (meetLC M C δ) * M.norm2 = Line.offset M C.center ^ 2 + δ ^ 2 := by
    simp only [dist2, meetLC, Line.norm2, Line.offset] at *
    field_simp
    ring
  simp only [Circle.On, disc]
  constructor
  · intro h; rw [h] at key; linear_combination -key
  · intro h
    apply mul_right_cancel₀ hN
    linear_combination key + h

theorem cross_sq {p : Point K} (hM : M.On p) (hC : C.On p) : cross M C p ^ 2 = disc M C := by
  simp only [Line.On, Circle.On, dist2, cross, disc, Line.norm2, Line.offset] at *
  linear_combination (M.a ^ 2 + M.b ^ 2) * hC
    - (M.c - M.a * C.center.x - M.b * C.center.y
      + M.a * (p.x - C.center.x) + M.b * (p.y - C.center.y)) * hM

theorem eq_meetLC (hN : M.norm2 ≠ 0) {p : Point K} (hM : M.On p) :
    p = meetLC M C (cross M C p) := by
  simp only [Line.On] at hM
  ext
  · simp only [meetLC]
    rw [← sub_eq_iff_eq_add', eq_div_iff hN]
    simp only [Line.norm2, Line.offset, cross]
    linear_combination M.a * hM
  · simp only [meetLC]
    rw [← sub_eq_iff_eq_add', eq_div_iff hN]
    simp only [Line.norm2, Line.offset, cross]
    linear_combination M.b * hM

/-- The common points of a line and a circle are exactly the `meetLC` of the roots of `disc`. -/
theorem on_line_circle_iff (hN : M.norm2 ≠ 0) (p : Point K) :
    M.On p ∧ C.On p ↔ ∃ δ, δ ^ 2 = disc M C ∧ p = meetLC M C δ := by
  constructor
  · rintro ⟨hM, hC⟩
    exact ⟨_, cross_sq hM hC, eq_meetLC hN hM⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨on_line_meetLC hN δ, (on_circle_meetLC_iff hN δ).2 hδ⟩

theorem col_meetLC (hN : M.norm2 ≠ 0) (δ ε η : K) :
    Col (meetLC M C δ) (meetLC M C ε) (meetLC M C η) := by
  simp only [Col, meetLC]
  field_simp
  ring

theorem offset_map (f : K →+* L) (M : Line K) (o : Point K) :
    Line.offset (M.map f) (o.map f) = f (Line.offset M o) := by
  simp [Line.offset]

theorem disc_map (f : K →+* L) (M : Line K) (C : Circle K) :
    disc (M.map f) (C.map f) = f (disc M C) := by
  simp [disc, Line.norm2_map, offset_map]

theorem meetLC_map (f : K →+* L) (M : Line K) (C : Circle K) (δ : K) :
    (meetLC M C δ).map f = meetLC (M.map f) (C.map f) (f δ) := by
  ext <;> simp [meetLC, offset_map, Line.norm2_map, map_div₀]

end Compass
