import Compass.Plane.Map

/-!
# Two lines

Story: `Compass`.

* `Line.det`, `meetLL`: the crossing of two lines by Cramer's rule (no square root).
* `on_meetLL_left`, `on_meetLL_right`, `eq_meetLL`: when `det ≠ 0` it lies on both lines and is
  the only such point.
* `meetLL_map`: it commutes with field maps.
-/

namespace Compass

variable {K L : Type*} [Field K] [Field L]

/-- The determinant of two lines; they cross in one point exactly when it is nonzero. -/
def Line.det (M N : Line K) : K := M.a * N.b - M.b * N.a

/-- The crossing of two lines (meaningful when `det ≠ 0`). -/
def meetLL (M N : Line K) : Point K :=
  ⟨(M.c * N.b - M.b * N.c) / Line.det M N, (M.a * N.c - M.c * N.a) / Line.det M N⟩

variable {M N : Line K}

theorem on_meetLL_left (h : Line.det M N ≠ 0) : M.On (meetLL M N) := by
  simp only [Line.On, meetLL]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
  simp only [Line.det]
  ring

theorem on_meetLL_right (h : Line.det M N ≠ 0) : N.On (meetLL M N) := by
  simp only [Line.On, meetLL]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
  simp only [Line.det]
  ring

theorem eq_meetLL (h : Line.det M N ≠ 0) {p : Point K} (hM : M.On p) (hN : N.On p) :
    p = meetLL M N := by
  simp only [Line.On] at hM hN
  ext
  · simp only [meetLL]; rw [eq_div_iff h]; simp only [Line.det]
    linear_combination N.b * hM - M.b * hN
  · simp only [meetLL]; rw [eq_div_iff h]; simp only [Line.det]
    linear_combination M.a * hN - N.a * hM

theorem det_map (f : K →+* L) (M N : Line K) : Line.det (M.map f) (N.map f) = f (Line.det M N) := by
  simp [Line.det]

theorem meetLL_map (f : K →+* L) (M N : Line K) :
    (meetLL M N).map f = meetLL (M.map f) (N.map f) := by
  ext <;> simp [meetLL, det_map, map_div₀]

end Compass
