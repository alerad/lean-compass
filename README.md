# Compass

**Ruler-and-compass constructions in Lean 4.** Write down the instructions, run them in an exact field, and prove what every successful run must produce.

[First construction](docs/getting-started.md) · [Illustrated manual](https://alerad.github.io/lean-compass/) · [Animated article](https://alerad.github.io/lean-compass/articles/arithmetic-of-motion/) · [Interactive examples](Examples/README.md) · [API map](docs/api.md) · [Release notes](CHANGELOG.md)

## A pentagon and a pentagram from the same construction

<p align="center">
  <img src="docs/assets/twins.svg" width="820" alt="Galois-conjugate realizations of one construction: a pentagon and a pentagram">
</p>

The same fourteen instructions admit two Galois-conjugate realizations. In one, the compass opening is the side of a regular pentagon. In the other, it is a diagonal. Both walks return to their starting point after five steps.

Compass verifies both realizations in Lean. [Ink](https://github.com/alerad/lean-ink) draws the corresponding points and lets you compare them in a linked viewer. [Why the walks differ](docs/classics/pentagon.md)

## Try the linked diagrams

Install [elan](https://github.com/leanprover/elan) and Git. Lean and Mathlib are pinned to **v4.35.0**. Lake fetches [Ink](https://github.com/alerad/lean-ink) automatically.

```sh
git clone https://github.com/alerad/lean-compass.git
cd lean-compass
lake exe cache get
lake build Compass Compass.Ink
```

Open the folder in VS Code with the Lean extension. In [Explore.lean](Examples/Explore.lean), put the cursor on `#explore twinPanels`. Compare references **6** (golden cut), **9** (first step) and **17** (return). Move down to `#animate pentReplay` to see the steps in order.

For a smaller first experiment, [intersect a line and a circle](docs/getting-started.md). The construction core needs no renderer.

## Construct a midpoint

```lean
import Compass
open Compass

example : Build.compile 2 (Build.midpoint ⟨0⟩ ⟨1⟩) = midpointProg := midpoint_compiles

example {K : Type} [Field K] [NeZero (2 : K)] {a b : Ink.Point K} {out : List (Obj K)}
    (h : Realizes midpointProg [.pt a, .pt b] out) :
    ∃ p, out[8]? = some (.pt p) ∧ IsMidpoint a b p :=
  midpointProg_isMidpoint h
```

Typed references distinguish operand kinds. The evaluator still checks the given
indices and whether crossings exist. Direct and negated branches refer to an oracle
root, not to upper and lower points. Correctness applies to every realization.

### Draw just the arcs

![Four compass swings construct a perpendicular bisector](docs/assets/bisector.svg)

[Watch the bisector](docs/assets/bisector.svg) · [Run the example](Examples/Bisector.lean)

For a rational example, take AB = 6 and use a third given G to set the
opening AG = 5. The program constructs two circles. The animation draws
only four short arcs, crossing at (0, 4) and (0, −4), then rules the line
through them. Lean checks the run and the midpoint. `Bisector.unique`
proves that each pair of arcs selects exactly one crossing.

```lean
import Compass.Ink
#animate Compass.Bisector.story with { playback := .once, camera := .fixed ((-6,-6),(6,6)) }
```

`arcMotion_swing` fixes the needle and opening; `arcMotion_on` keeps the
pencil on the directed arc at every Ink time. This is an incidence guarantee,
not a claim that the sampled frames cover the arc. The storyboard illustrates
instrument strokes; use `runTimeline` for certified program prefixes.

## Historical construction: John Dee, 1564

[The geometry of *Monas Hieroglyphica*](docs/historical/monas.md) ·
[Instrument animation](docs/assets/monas-story.svg) · [Lean source](Examples/Monas.lean)

Three givens suffice to construct all fourteen named points in this
reconstruction of Theorem XXIII. The defining coordinates are integers,
yet the two crossings of the Sun and Moon require √7.

## Application: one construction, two square roots

Open the compass to `|BP|`, where `P` is the golden cut, and step it around the unit circle from
`B`. Over the field `ℚ(√5)(sin 36°)` the fifth step returns to `B`: a regular pentagon.

A crossing step does not know which of its two crossings is "the left one"; the field only knows
a square root up to sign. The Galois map `τ` of the field fixes the given points, so it carries
the run to another run of **the same construction**. That run opens the compass to `|BP'|`, the
diagonal, and visits the vertices in the order of the pentagram.

The two statements below are excerpts. [Run the example](Examples/Pentagon.lean) to check the vertex order.

```text
/-- Stepping `|BP|` around the circle returns to `B` after five steps. -/
theorem pentProg_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF) ∧
      out[9]? = some (.pt V1) ∧ out[11]? = some (.pt V2) ∧ out[13]? = some (.pt V3) ∧
      out[15]? = some (.pt V4) ∧ out[17]? = some (.pt B)

/-- The same steps with the other roots trace the pentagram. -/
theorem pentagram_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF') ∧
      out[9]? = some (.pt V3) ∧ out[11]? = some (.pt V1) ∧ out[13]? = some (.pt V4) ∧
      out[15]? = some (.pt V2) ∧ out[17]? = some (.pt B)
```

## The classics

| Result | Statement |
| --- | --- |
| `midpointProg_correct` | Euclid's bisection ends in the midpoint in every realization, over any field of characteristic `≠ 2`. |
| `goldenCut_complete` | The golden cut lands on `P = (1/φ, 0)` or `P' = (−φ, 0)`. |
| `goldenCut_twin` | Conjugation `√5 ↦ −√5` carries the golden cut to itself and swaps `P` and `P'`. |
| `pentProg_runs`, `pentagram_runs` | The pentagon and the pentagram are one construction. |
| `sq_three_of_equilateral` | If an equilateral triangle over a field has nonzero squared side length, then `3` is a square in that field. |
| `Pent.no_equilateral` | The pentagon field has no equilateral triangles, so Euclid I.1 is refused over it. |

<p align="center">
  <img src="docs/assets/golden-cut.svg" width="360" alt="The golden cut: one arc crosses the diameter at P and P'">
</p>

The arc about `M` through `B` crosses the diameter twice. `P` is inside the unit circle and `P'`
outside: a field map keeps incidence, not order.

## How it is organised

* `Compass`: Ink’s exact plane, intersection solvers, construction programs,
  execution, field transport, midpoint and Euclid I.1. No graphics or field towers.
  `Compass.Point` (formerly `Pt`), `Line` and `Circle` are aliases, not conversions.
* `Compass.Instruments`: poses and motion laws. Fixed opening and needle imply
  pencil incidence, not full-circle coverage.
* `Compass.Fields`: square-root oracles and quadratic towers.
* `Compass.Applications`: import this instead of just `Compass` for the golden cut,
  pentagon, conjugate constructions and field-specific obstructions.
* `Compass.Ink.Scene`: exact scenes and timelines for arbitrary fields with an
  observer. `Compass.Ink` adds widgets, illustrated instruments and the applications.
  See [the interactive tour](Examples/README.md).

The [gallery](Figures.lean) reuses the same scenes. Only observation approximates
coordinates; neither the construction machine nor the prefix proofs use screen data.

## Further reading

- [The Arithmetic of Motion](docs/articles/arithmetic-of-motion/README.md): finite cycles and the word problem for ℤ.
- [Ink’s animation guide](https://github.com/alerad/lean-ink/blob/main/docs/animation.md): how to build your own moving diagrams.
- To regenerate the static gallery, run `lake build Figures`, then `lake env lean --run Figures.lean`. This writes SVG and PNG files under `docs/assets/`.

[Apache-2.0](LICENSE)
