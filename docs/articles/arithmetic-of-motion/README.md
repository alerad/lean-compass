# The Arithmetic of Motion

**Finite cycles and the word problem for ℤ**

For words u and v in one generator
and its inverse, reduce u v⁻¹ by cancelling adjacent inverse pairs. If the
result has length r, agreement on the cycle of length r + 1 is equivalent
to agreement on every pointed set with a bijection. The cycle depends
on the words; the bound need not be minimal.

This is an expository formalization of residual finiteness in the
one-generator case. Section VI gives the [single-cycle test](../../../Compass/Motion.lean)
(`finite_test`) and the more general separating-family criterion (`complete`).
Sections VII–VIII identify the observational quotient with the integers
under concatenation and substitution.

[Read the animated article online](https://alerad.github.io/lean-compass/articles/arithmetic-of-motion/) or open the downloaded [index.html](index.html) in a browser. Each page
has a linkable fragment (#1 through #8). Pick an experiment to play it, or
drag the slider. The optional drawer shows the corresponding Lean excerpt.

## Authoring

The chapter text lives in the module comments beginning with a level-two
heading in [Motion](../../../Compass/Motion.lean) and
[MotionComparison](../../../Compass/MotionComparison.lean). The reader uses
plain paragraphs, not arbitrary Markdown. Keep one group of experiments per
heading, in order, in [Examples/Motion.lean](../../../Examples/Motion.lean).
Change layout and interactions in `scripts/templates/reader.html.in`, not the generated page.

From the project root:

```sh
lake build
python3 scripts/build-motion.py
python3 Tests/Motion.py  # optional: Python Playwright with Chromium
```

Rebuild after editing the Lean sources. The reader runs offline.

## What is checked?

The first seven pages use reversible maps, lists, finite clocks and natural
lengths. The quotient uses all finite dials; the completeness theorem covers
any separating family. The last page explicitly compares with Lean integers
by a bijection preserving join and substitution. This is not a claim about
the transitive dependencies of Mathlib or an implementation of a ring instance.

[Clock.lean](../../../Compass/Ink/Clock.lean) connects the abstract dial to
Compass. Section I adds a drafting prelude before the program. Equal openings at
the ends of the diameter produce a perpendicular through O, and repeating
the procedure at half scale locates M. `Draft.bisectors` checks the equal
distances and midpoint coordinates; `Draft.cross` checks the perpendicular
and B. These are coordinate checks, not extra steps of `pentProg`.
The pencil lifts during `adjust`; `adjust_ends` verifies the two settings.
For each chord, `Draft.approach_valid` checks the approach arc and
`Draft.mark_swing` verifies both halves of the short mark. Its midpoint
in the animation is the exact crossing. The 72° label is a geometric
explanation (one fifth of a turn), not an input or a formal angle theorem.

The pentagon program starts from O, the right endpoint, the left
midpoint M and the bottom point B. Its output slots supply the golden cut P
and the five landings (including B again). The first swing goes from P to
the first vertex. Each later swing starts at the preceding vertex.
The angles between frames are not computed by the browser.

For each displayed size (3, 4, 5, 6, 8), Lean checks distinct vertices, rim
incidence and both neighboring distances. For every journey and either
next instruction, `Wheel.tick` proves a fixed needle and opening throughout
the swing and the correct final stop. `Wheel.observe` links equality of
these points back to abstract clock equality. Only the pentagon has a
full Compass program in this book; the other four start with exact points.
The arithmetic theorem uses abstract finite dials, not an assumption that
every regular polygon is constructible. The synchronization theorem is
componentwise agreement, not the general CRT.

The exporter samples Ink animations into SVG with fixed cameras. The
publisher deduplicates frames. The offline reader plays them back; no
JavaScript geometry or Lean server is needed. The proofs concern the exact
models, not camera rounding, SVG, or browser pixels.
