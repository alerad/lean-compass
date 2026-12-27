# The geometry of John Dee’s *Monas Hieroglyphica* (1564)

<p align="center"><img src="../assets/monas.svg" width="400" alt="The unornamented reconstruction: a semicircle above a circle with a marked centre, a cross and two smaller semicircles below"></p>

[Watch the construction](../assets/monas-story.svg) · [Open the Lean example](../../Examples/Monas.lean) · [Read the source](https://www.esotericarchives.com/dee/monad.htm)

In Theorem XXIII, Dee gives the draughtsman a common measure, a sequence
of instructions and a check on the result: the central axis should measure
nine units. He also says which lines to hide. Here we follow the written
measurements, without the optional ornamental rings and parallel strokes.

## One measure, four arms

Take A as the origin, AB as one unit upwards. Extend three units down to C,
then two units left and right from A to D and E. Both strokes measure four
units. But A bisects only the horizontal one: the upright divides 3:1.

<img src="../assets/monas-construction.svg" width="45%" alt="Fourteen named points and auxiliary diameters"> <img src="../assets/monas-measured.svg" width="45%" alt="Nine equal intervals alongside CK">

Go two units up from B to I. The circle centred at I through B meets the
axis again at R. Move one more unit to K. Counting from C gives
**3 + 1 + 2 + 2 + 1 = 9**. The Lean proof uses squared distances:

```lean
import Compass.Ink
open Compass

def A : Point ℚ := ⟨0,0⟩
def B : Point ℚ := ⟨0,1⟩
def C : Point ℚ := ⟨0,-3⟩
def K : Point ℚ := ⟨0,6⟩

theorem nine_parts : dist2 C K = 9^2 * dist2 A B := by decide +kernel
```

## Which half of a circle?

![Cross, Sun, Moon and Aries in four stages at a common scale](../assets/monas-assembly.svg)

The Moon runs **below** its diameter FP. The two smaller arcs run **above**
OQ. They meet at C, and nowhere else. The proof of `horn_intersection`
uses completeness of the arc crossing calculation: both signs of the zero
discriminant root produce the same point. `horns_meet_real` checks the
supporting circle equations over the reals too.

![Reflection exchanges the blue and red arcs](../assets/monas-reflection.svg)

Reflection swaps the horns and reverses the traversal of the Moon and
the horizontal stroke. The marks change, but their point set does not:
`monas_symmetric` proves equality of the two rational supports.

## Try the instruments

[Play the 25-second animation](../assets/monas-story.svg). In the Lean infoview, scrub
the animation or select a component in `#explore explorer`. Hide the
construction lines, then select the Moon to inspect `lunar_pencil`. The
pencil lies on the chosen arc at **every rational animation time**.
This is not a claim that the sampled frames visit every point.

The animation follows the written measurements. The separate machine run
starts with just A, B and (1, 0), fixing an oriented unit frame. To draw
a horizontal through K, intersect a circle of radius 4 about K with one
of radius 5 about I. Since IK = 3, the resulting 3–4–5 triangle gives
a perpendicular at K. Repeat at C using A. These are modern auxiliary
steps, not a transcription of Dee’s procedure.

`monas_runs` certifies the particular rational run. `named_points` and
`supporting_circles` identify its results with the drawing. Inspect the
last explorer for the machine’s auxiliary objects and dependencies.

## Where do the Sun and Moon cross?

<img src="../assets/monas-detail.svg" width="400" alt="The blue solar circle and red lunar semicircle cross twice along the dashed horizontal">

Both radii are 2 and the centres are 3 apart. Subtract the circle equations:
the crossings have height 9/2 and satisfy x² = 7/4. In the real plane,
`real_crossings` puts both points **(±√7/2, 9/2)** on the selected lunar arc.

Over the rationals there is no common point. Compass computes a discriminant
of 63 using the unnormalised radical axis. The complete rational square-root
oracle refuses it, so `no_rational_intersection` rules out *every* rational
crossing. Constructing the strokes never required marking those two points.

**Source and editorial choices.** John Dee, *Monas Hieroglyphica* (Antwerp,
1564), XI, XV and XXIII, in [J. W. Hamilton-Jones’s English translation
(1947)](https://www.esotericarchives.com/dee/monad.htm). The coordinate frame,
arc orientations, colours and auxiliary construction are editorial choices.
The tangent configuration mentioned in XV need not be the arrangement
reconstructed here. The proofs concern this geometry, not Dee’s symbolic
interpretations.

### Reproduce

After following the [project README](../../README.md):

```sh
lake build Compass.Ink
lake env lean --run Examples/Monas.lean
python3 Tests/Gallery.py  # optional: Playwright with Chromium
```

[← Pentagon](../classics/pentagon.md) · [Contents](../README.md) · [API and source map →](../api.md)
