# Two cuts on one line

![The golden circle and the two points it cuts from the horizontal line](../assets/golden-cut.svg)

Start with the origin, (1,0), M = (−1/2,0) and B = (0,−1).
Draw the horizontal line through the first two points and the circle
centred at M through B. Its squared radius is 1/4 + 1 = 5/4.

## Why two answers?

On the horizontal line the equation becomes (x + 1/2)² = 5/4,
or x² + x = 1. The positive solution is (√5 − 1)/2 = 1/φ, where
φ = (1 + √5)/2. The other solution is −φ. Call the corresponding
points P and P′.

```lean
import Compass.Applications
open Compass

example {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    out[6]? = some (.pt P) ∨ out[6]? = some (.pt P') :=
  goldenCut_complete h

example : P.map Q5.conj = P' := conj_P
```

The [program](../../Compass/Classics/GoldenCut.lean) constructs the line
and circle in slots 4 and 5, then calls the solver twice. `goldenCut_runs`
exhibits a run with P followed by P′. The disjunction above is a different
claim: **every** realization puts one of those points in slot 6.

## Why call it a golden cut?

Let C = (1, 0). The cut P divides OC into a longer piece of length x
and a shorter one of length 1 − x. The circle equation says **1 − x = x²**.
So the short piece is the long piece multiplied by x, just as the long
piece is the whole multiplied by x. That repeated proportion is the
golden ratio when read from smaller to larger.

**Try it.** Replace √5 by −√5. The four givens stay fixed, but P moves
past the left end of the unit diameter. The equation survives; the
statement “between O and C” does not. In the [next construction](pentagon.md)
we use both answers as compass settings.

[← Euclid I.1](equilateral.md) · [Contents](../README.md) · [Pentagon →](pentagon.md)
