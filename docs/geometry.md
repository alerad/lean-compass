# Geometry · Which points are available?

A circle in Ink stores its centre and **squared radius**. That choice
lets us draw the circle through (1, 1) about the origin over ℚ, even
though its radius is √2.

```lean
import Compass
open Compass

def centre : Point ℚ := ⟨0,0⟩
def rim : Point ℚ := ⟨1,1⟩
def ringC := Circle.through centre rim
def axis := Line.through centre (⟨1,0⟩ : Point ℚ)

example : ringC.On rim := Circle.on_through centre rim
example : ringC.r2 = 2 := by decide +kernel
example : disc axis ringC = 2 := by decide +kernel
example (p : Point ℚ) :
    axis.On p ∧ ringC.On p ↔
      ∃ δ, δ ^ 2 = disc axis ringC ∧ p = meetLC axis ringC δ :=
  on_line_circle_iff (by decide +kernel) p
```

The last statement works in **both** directions. A root produces a
crossing, and every crossing gives a root. So on this axis a rational
crossing would give a rational square root of 2. Knowing a point on
the circle does not guarantee one on a particular line.

## How the solvers work

For a line ax + by = c, write N = a² + b² and let e be c minus the
left side evaluated at the centre. The line–circle discriminant is
r²N − e². If N is nonzero, pass a root δ to `meetLC`. Negating δ
selects the other candidate; they coincide when δ = 0.

| Inputs | Reduction | Required for the solver theorem |
| --- | --- | --- |
| Two lines | [Solve two linear equations](../Compass/Meet/LL.lean) | Nonzero determinant |
| Line and circle | [Find a discriminant root](../Compass/Meet/LC.lean) | Nonzero line norm squared |
| Two circles | [Subtract their equations](../Compass/Meet/CC.lean) and intersect the radical axis with the first circle | Nonzero radical-axis norm squared |

These hypotheses matter over arbitrary fields. Even a nonzero vector can
have squared length zero. A failed precondition means the solver theorem
doesn’t apply, not necessarily that the objects have no common point.

**Try it.** Replace the axis endpoint with `rim`. N is now 2, so the
discriminant is 4. Both crossings are rational. Which points are they?

[← Getting started](getting-started.md) · [Contents](README.md) · [Constructions →](constructions.md)
