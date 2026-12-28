# One program, two walks

![The same starting points and instructions yield a pentagon and a pentagram](../assets/twins.svg)

Both diagrams show realizations of the same fourteen instructions.
A field automorphism fixes the four given points and carries the first
realization to the second. It takes a side of the pentagon to a diagonal,
so the order of the vertices changes.

## Where the walks part company

In the [golden cut](golden-cut.md), a circle about M meets the horizontal
line twice. The point P sits inside the unit circle. P′ is outside it.
Set the compass to BP and you get a side. Set it to BP′ and you get a
diagonal. At each step after the first, take the crossing that doesn’t
send you straight back.

Why does changing a sign change the opening? A cut at (x, 0) sits one
unit above B = (0, −1). By Pythagoras the squared opening is **1 + x²**.
The cut satisfies **x² + x = 1**, so the same number is **2 − x**.

| Cut | Horizontal coordinate x | Squared opening |
| --- | --- | --- |
| P | (−1 + √5)/2 | (5 − √5)/2 |
| P′ | (−1 − √5)/2 | (5 + √5)/2 |

Changing √5 to −√5 exchanges the rows. The longer opening is the golden
ratio times the shorter one. To check this, divide the squared openings:
their ratio is (3 + √5)/2, the square of the golden ratio.

[Inspect both walks in Lean](../../Examples/Explore.lean) · [Replay the side walk](../assets/pentagon-replay.svg)

## Read the run by slot, not by location

| Slot | Side | Diagonal |
| --- | --- | --- |
| 3 | B | B |
| 6 | P | P′ |
| 9 | V1 | V3 |
| 11 | V2 | V1 |
| 13 | V3 | V4 |
| 15 | V4 | V2 |
| 17 | B | B |

The construction produces the circles and vertices. Ink joins consecutive
vertices with coloured segments to show the path. The overlay adds no
construction steps.

## Why this is the same program

Imagine replacing √5 by −√5 in the coordinates of every point computed
so far. The four starting points have rational coordinates, so they stay
put. A line through two points still goes through their images, because
substitution preserves the additions and products in the line equation.
The same reasoning works for circles. If a step used a square root, its
image still squares to the required value, though it may have the other sign.

The vertices need one more square root. The [field map τ](../../Compass/Fields/Pent.lean)
extends the substitution to that larger field. The proof below applies it
to **every entry in a legal construction history**, including the auxiliary
circles. A legal history (`Realizes`) allows either root. Repeating a
deterministic evaluation with the same inputs would just give the same walk.

```lean
import Compass.Applications
open Compass

example {out : List (Obj F)} (h : Realizes pentProg pentGivens out) :
    Realizes pentProg pentGivens (out.map (Obj.map Pent.tau)) :=
  pentProg_twin h
```

[The two existence proofs](../../Compass/Classics/Pentagon.lean),
`pentProg_runs` and `pentagram_runs`, give the walks in the table.
The transport theorem does not say *every* run visits five distinct
vertices. Choosing the preceding vertex again can retrace an edge.

## Why does it take four applications to get back?

Look down the two vertex columns. V1 maps to V3. Find V3 in the **left**
column and read across again. The full cycle is **V1 → V3 → V4 → V2 → V1**.
After two applications the compass has its original opening, but the first
step goes left instead of right. The pentagon is the same; the walk is reversed.

Here is the extra sign hiding in the picture. The horizontal coordinate
of V2 is a number s with s² = (5 − √5)/8. The map sends s to φs, where
φ is the golden ratio. Apply it again: φ becomes (1 − √5)/2, whose
product with φ is −1. So **τ² sends s to −s** even though it fixes √5.
On these vertices that flips left and right. Two more applications undo it.

```lean
import Compass.Applications
open Compass

def nextVertex (p : Point F) := p.map Pent.tau

example : nextVertex (nextVertex V1) = V4 := by
  unfold nextVertex
  rw [tau_vertices.2.1, tau_vertices.2.2.2.1]

example : nextVertex (nextVertex (nextVertex (nextVertex V1))) = V1 := by
  unfold nextVertex
  obtain ⟨_, h1, h2, h3, h4⟩ := tau_vertices
  rw [h1, h3, h4, h2]
```

**Try it.** Select slot 9 in the linked inspector. Now select slot 17.
Why do the highlighted locations disagree in the first case and agree
in the second? Compare `tau_vertices` with the rational coordinates of B.

## Exercise: constructing the side from a marked radius

Given a circle with centre O and marked radius OC, construct an inscribed
regular pentagon without measuring angles.

![The given radius OC, the auxiliary diameter AC and the arc locating P](../assets/g-setup.svg)

1. **Construct perpendicular diameters.** Extend CO through O to the opposite
   point A. With radius AC, draw arcs centred at A and C on both sides of AC.
   The line through their intersections is the perpendicular bisector of AC.
   Denote its lower intersection with the given circle by B.
2. **Bisect AO.** Repeat the construction with centres A and O and radius AO.
   The perpendicular bisector meets AO at its midpoint M.
3. **Locate P.** Draw an arc centred at M through B. Its intersection with
   the segment OC is P. The length BP is the side of the inscribed pentagon.

![The length BP transferred to the circle and the two vertex orders](../assets/g-walk.svg)

4. **Transfer the length BP.** Label B as vertex 1. With centre B and radius BP,
   mark the intersection on the right of the vertical diameter as vertex 2.
   Keeping the opening fixed, centre the compass at each successive vertex
   and select the intersection other than the preceding vertex. The fifth
   step returns to B. Join consecutive vertices to obtain the pentagon.
5. **Compare the vertex orders.** Joining alternate vertices gives the pentagram
   **1 → 3 → 5 → 2 → 4 → 1**. How does this order compare with the conjugate realization?

[The Lean example](../../Examples/Pentagon.lean) computes the initial points
in coordinates. The proof `setup` identifies O, C, M and B as program inputs;
the auxiliary bisections precede the fourteen instructions. The proof
`opening` verifies that BP equals the length of the first side.

The diagonal walk in the table runs **1 → 4 → 2 → 5 → 3 → 1**. The proof `same_star` checks that reversing this list gives the path above.

[← Golden cut](golden-cut.md) · [Contents](../README.md) · [Historical reconstruction →](../historical/monas.md)
