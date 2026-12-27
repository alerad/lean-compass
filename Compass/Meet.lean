import Compass.Meet.LL
import Compass.Meet.LC
import Compass.Meet.CC
import Headline

/-!
# Meet: where lines and circles cross

Two lines cross by Cramer's rule. A line and a circle cross in
`meetLC L C δ = centre + (a e − b δ, b e + a δ)/(a² + b²)` where `δ` is **a root of the
discriminant, passed in as an argument**: the two crossings are `δ` and `−δ`, and the field is
never asked which one is "left". Two circles cross where their radical axis crosses the first.

Each formula is proved **correct and complete**: the crossings are exactly the `meetLC` (or
`meetCC`) of the roots of the discriminant, and every formula commutes with field maps, which
move the root `δ` to `f δ`.
-/

namespace Compass

/-- **The common points of a line and a circle are the `meetLC` of the roots of `disc`.** -/
headline on_line_circle_iff {K : Type*} [Field K] {M : Line K} {C : Circle K}
    (hN : M.norm2 ≠ 0) (p : Point K) :
    M.On p ∧ C.On p ↔ ∃ δ, δ ^ 2 = disc M C ∧ p = meetLC M C δ

/-- **The common points of two circles are the `meetCC` of the roots of `discCC`.** -/
headline on_circle_circle_iff {K : Type*} [Field K] {C D : Circle K}
    (hN : (radAxis C D).norm2 ≠ 0) (p : Point K) :
    C.On p ∧ D.On p ↔ ∃ δ, δ ^ 2 = discCC C D ∧ p = meetCC C D δ

/-- **The two lines' crossing is the only common point.** -/
headline eq_meetLL {K : Type*} [Field K] {M N : Line K} (h : Line.det M N ≠ 0) {p : Point K}
    (hM : M.On p) (hN : N.On p) : p = meetLL M N

#headlines [on_meetLL_left, on_meetLL_right, on_line_meetLC, on_circle_meetLC_iff, eq_meetLC, col_meetLC, meetLL_map, meetLC_map, disc_map, meetCC_map, discCC_map]

/-! Constructive: no `Classical.choice`. -/
#headline cross_sq [propext, Quot.sound]
#headline on_radAxis_iff [propext, Quot.sound]
#headline norm2_radAxis [propext, Quot.sound]

end Compass
