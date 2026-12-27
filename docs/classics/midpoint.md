# Bisect a segment

Every point on two circles of equal radius is equidistant from their
centres. Find two distinct such points and the line joining them cuts
the segment between the centres at its midpoint.

## Why the opening disappears

Put A at (−3, 0) and B at (3, 0). If a crossing is (x, y), its squared
distances to the centres agree:

**(x + 3)² + y² = (x − 3)² + y².**

Cancel the matching terms. All that remains is 12x = 0. So in the usual
plane every crossing lies on the vertical line x = 0, whatever opening
you used. Two distinct crossings determine that line. It meets AB at
(0, 0). The opening controls whether you can draw the line, but not
where it meets AB.

## Read the seven steps

Starting with A and B in slots 0 and 1, [midpointProg](../../Compass/Classics/Midpoint.lean)
builds the following table.

| Slots | Operation |
| --- | --- |
| 2, 3 | Draw the circle about A through B and the circle about B through A. |
| 4, 5 | Take their two crossings using opposite oracle signs. |
| 6 | Rule the line through 4 and 5. |
| 7 | Rule AB. |
| 8 | Intersect lines 6 and 7. |

```lean
import Compass
open Compass

example : Build.compile 2 (Build.midpoint ⟨0⟩ ⟨1⟩) = midpointProg :=
  midpoint_compiles

example {K : Type} [Field K] [NeZero (2 : K)] {a b : Point K}
    {out : List (Obj K)} (h : Realizes midpointProg [.pt a,.pt b] out) :
    out[8]? = some (.pt (Compass.Point.mid a b)) :=
  midpointProg_correct h
```

Swapping the crossings reverses the description of line 6 but not its
intersection with AB. If a realization tries to reuse the same point,
line 6 cannot be formed. The theorem assumes a **finished** run and
requires 2 to be invertible. It does not promise those crossings exist.

## A different opening makes the demonstration rational

![Four strokes and the straightedge](../assets/bisector.svg)

For A = (−3,0) and B = (3,0), the first recipe uses radius 6, requiring
height √27. The [animated variant](../../Compass/Ink/Bisector.lean)
uses a third given G = (−3,5) to copy a radius of 5 instead.
The height is now √(25 − 9) = 4. The two crossings are (0,±4).

**Try it.** What happens with radius 3? The two circles touch at the
midpoint itself. That gives only one crossing, so the instruction to
join two crossings still fails.

[← Field theory](../field-theory.md) · [Contents](../README.md) · [Euclid I.1 →](equilateral.md)
