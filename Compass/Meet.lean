import Compass.Meet.LL
import Compass.Meet.LC
import Compass.Meet.CC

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

/- **The common points of a line and a circle are the `meetLC` of the roots of `disc`.** -/
example {K : Type*} [Field K] {M : Line K} {C : Circle K}
    (hN : M.norm2 ≠ 0) (p : Point K) :
    M.On p ∧ C.On p ↔ ∃ δ, δ ^ 2 = disc M C ∧ p = meetLC M C δ :=
  on_line_circle_iff hN p

/- **The common points of two circles are the `meetCC` of the roots of `discCC`.** -/
example {K : Type*} [Field K] {C D : Circle K}
    (hN : (radAxis C D).norm2 ≠ 0) (p : Point K) :
    C.On p ∧ D.On p ↔ ∃ δ, δ ^ 2 = discCC C D ∧ p = meetCC C D δ :=
  on_circle_circle_iff hN p

/- **The two lines' crossing is the only common point.** -/
example {K : Type*} [Field K] {M N : Line K} (h : Line.det M N ≠ 0) {p : Point K}
    (hM : M.On p) (hN : N.On p) : p = meetLL M N :=
  eq_meetLL h hM hN

#check on_meetLL_left
#check on_meetLL_right
#check on_line_meetLC
#check on_circle_meetLC_iff
#check eq_meetLC
#check col_meetLC
#check meetLL_map
#check meetLC_map
#check disc_map
#check meetCC_map
#check discCC_map

/-! Constructive: no `Classical.choice`. -/
#check cross_sq
#check on_radAxis_iff
#check norm2_radAxis

end Compass
