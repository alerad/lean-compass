import Compass.Meet.LC

/-!
# Two circles, through their radical axis

Story: `Compass`.

Subtracting the equations of two circles leaves a line, the **radical axis**; on the first circle,
being on the second is the same as being on that line. So two circles meet where the axis meets
the first circle, and everything about `meetLC` applies.

* `radAxis`, `on_radAxis_iff`: the axis, and the equivalence above.
* `norm2_radAxis`: its `norm2` is `4·dist2` of the centres, so concentric circles have no axis.
* `discCC`, `meetCC`, `on_circle_circle_iff`: the crossings are exactly the `meetCC C D δ` with
  `δ² = discCC C D`.
* `meetCC_map`, `discCC_map`, `radAxis_map`: field maps commute with all of it.
-/

namespace Compass

variable {K L : Type*} [Field K] [Field L]

/-- The radical axis of two circles. -/
def radAxis (C D : Circle K) : Line K :=
  ⟨2 * (D.center.x - C.center.x), 2 * (D.center.y - C.center.y),
   C.r2 - D.r2 + (D.center.x ^ 2 + D.center.y ^ 2) - (C.center.x ^ 2 + C.center.y ^ 2)⟩

theorem on_radAxis_iff {C D : Circle K} {p : Point K} (hC : C.On p) :
    D.On p ↔ (radAxis C D).On p := by
  simp only [Circle.On, Line.On, radAxis, dist2] at *
  constructor <;> intro h
  · linear_combination hC - h
  · linear_combination hC - h

theorem norm2_radAxis (C D : Circle K) :
    (radAxis C D).norm2 = 4 * dist2 C.center D.center := by
  simp only [Line.norm2, radAxis, dist2]; ring

/-- The discriminant of two circles. -/
def discCC (C D : Circle K) : K := disc (radAxis C D) C

/-- The crossing of two circles chosen by the root `δ` of `discCC`. -/
def meetCC (C D : Circle K) (δ : K) : Point K := meetLC (radAxis C D) C δ

/-- The common points of two circles are exactly the `meetCC` of the roots of `discCC`. -/
theorem on_circle_circle_iff {C D : Circle K} (hN : (radAxis C D).norm2 ≠ 0) (p : Point K) :
    C.On p ∧ D.On p ↔ ∃ δ, δ ^ 2 = discCC C D ∧ p = meetCC C D δ := by
  simp only [discCC, meetCC]
  rw [← on_line_circle_iff hN]
  constructor
  · rintro ⟨hC, hD⟩; exact ⟨(on_radAxis_iff hC).1 hD, hC⟩
  · rintro ⟨hA, hC⟩; exact ⟨hC, (on_radAxis_iff hC).2 hA⟩

theorem radAxis_map (f : K →+* L) (C D : Circle K) :
    (radAxis C D).map f = radAxis (C.map f) (D.map f) := by
  ext <;> simp [radAxis, map_ofNat]

theorem discCC_map (f : K →+* L) (C D : Circle K) :
    discCC (C.map f) (D.map f) = f (discCC C D) := by
  simp [discCC, ← radAxis_map, disc_map]

theorem meetCC_map (f : K →+* L) (C D : Circle K) (δ : K) :
    (meetCC C D δ).map f = meetCC (C.map f) (D.map f) (f δ) := by
  simp [meetCC, ← radAxis_map, meetLC_map]

end Compass
