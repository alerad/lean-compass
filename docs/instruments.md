# Instruments · Draw only what you need

![Two pairs of short arcs mark the crossings used by the straightedge](assets/bisector.svg)

[Replay the strokes](assets/bisector.svg) · [Open the storyboard](../Examples/Bisector.lean)

The construction above uses two **circles**, but the pencil leaves four
**arcs**. A third object, the **pose**, records where the needle and
pencil are at a particular instant. Keeping these separate lets us hide
most of a circle without changing the program or its proof.

## Choose a directed stroke

```lean
import Compass.Ink
open Compass

def quarter : Ink.CircularArc ℚ :=
  ⟨Circle.through ⟨0,0⟩ ⟨1,0⟩, ⟨1,0⟩, ⟨0,1⟩, .counterclockwise⟩

theorem valid : quarter.Valid := by decide +kernel
example : quarter.On ⟨3/5,4/5⟩ := by decide +kernel
example : ¬ quarter.On ⟨-1,0⟩ := by decide +kernel

example (t : Ink.Time) : quarter.On (arcMotion quarter t).pencil :=
  arcMotion_on quarter valid t

example : ((swingArc 0 quarter).map strokesOnly).sweptSupport = (Ink.draw quarter).support :=
  sweptSupport_swingArc 0 quarter valid

#animate swingArc 0 quarter with {camera := .fixed ((-2,-2),(2,2))}
```

Validity checks the endpoints against the supporting circle. Membership
also checks the side of the directed chord. Switch to `.clockwise` without
swapping endpoints and both example tests flip. Equal endpoints specify
a zero-length arc; use `swingCircle` for a full turn.

## What the motion proof buys you

`arcMotion_swing` fixes the needle and squared opening. `arcMotion_on`
says more: the pencil stays on the chosen arc at **every** rational time,
including between displayed frames. Neither says the sampled dots exhaust
the mathematical arc.

**What ink stays on the page?** The arm sweeps across the interior of
the circle, so taking the union of whole frames would include extra points.
`strokesOnly` keeps just the marks on the strokes layer. Every partial
stroke lies inside the chosen arc, and the last frame contains all of it.
That proves exact coverage even if you never display most frames.

For a straightedge with distinct endpoints,
`StraightedgePose.guides_pencil` proves incidence with its supporting line.

To restrict an intersection, supply a discriminant root to `arcCrossings`.
It tests both signs and removes duplicates. With a valid root and nonzero
radical-axis norm squared, `mem_arcCrossings_iff` proves the list contains
exactly the common points of the two arcs. See the [worked bisector](classics/midpoint.md).

[← Constructions](constructions.md) · [Contents](README.md) · [Visualization →](visualization.md)
