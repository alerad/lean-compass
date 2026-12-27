# Compass · A field guide

**Can you draw two circles without being able to mark where they cross?**
Yes. Try Euclid’s first construction with rational coordinates. Both circles
are easy to describe. Neither intersection has rational coordinates.

Compass lets you write down the steps, run them in a chosen field, and prove
what the result must be. Ink draws the same objects. A picture can suggest
a crossing; the construction still has to produce its coordinates.

![The same five steps around a circle, using a side and a diagonal](assets/twins.svg)

## Finite cycles and word equality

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
