# Compass · Ruler-and-compass constructions in Lean 4

Euclid’s first construction asks for an equilateral triangle on a given
segment. With endpoints (0, 0) and (1, 0), both circles have equations
over ℚ, but their intersections have coordinates (1/2, ±√3/2).

Compass distinguishes the instructions of a construction from its
realizations over a chosen field. Lean checks the geometric properties
of those realizations. Ink draws the same objects.

![The same five steps around a circle, using a side and a diagonal](assets/twins.svg)

## Finite cycles and the word problem for ℤ

[The Arithmetic of Motion](articles/arithmetic-of-motion/index.html) asks when two words in a
permutation and its inverse agree on every set. Section VI constructs a
finite cycle that decides the question for a given pair. The final sections
identify the quotient of words by observational equivalence with the integers.
The illustrated article runs offline.

## A short route through the mathematics

Follow the two crossings of a pair of circles. In the
[midpoint construction](classics/midpoint.md) their order makes no
difference. In [Euclid I.1](classics/equilateral.md) neither may be
available. At the [golden cut](classics/golden-cut.md) a line meets a
circle twice, and now the choice changes the entire drawing.

[One program, two walks](classics/pentagon.md) explains the picture above.
Follow a single corner in each walk. Which points do the two walks visit
in the same order, and where do they first differ?

## Learn the tools

1. [Getting started](getting-started.md) — construct a point and check its position.
2. [Geometry](geometry.md) — turn incidence into an equation for a root.
3. [Constructions](constructions.md) — write a program and certify a run.
4. [Instruments](instruments.md) — distinguish a circle from a pencil stroke.
5. [Visualization](visualization.md) — inspect, compare and replay.
6. [Field theory](field-theory.md) — decide what a failed run tells you.

## Follow a construction

| Question | Chapter |
| --- | --- |
| Does it matter which crossing comes first? | [Bisect a segment](classics/midpoint.md) |
| Why does the compass stop? | [Euclid I.1](classics/equilateral.md) |
| Which root is the golden cut? | [Two cuts on one line](classics/golden-cut.md) |
| Why does a sign change turn a pentagon into a star? | [One program, two walks](classics/pentagon.md) |
| How much of a historical diagram can we recover from three points? | [Dee’s Monas](historical/monas.md) |

[API and source map](api.md) · [Runnable examples](../Examples/README.md) · [Project](../README.md)

Read these pages directly on GitHub, or open [the browser edition](index.html)
from a checkout. The drawings work without Lean. For interactive selection
and theorem statements, open the linked Lean files in the infoview.
