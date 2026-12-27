# One program, two walks

![The same starting points and instructions yield a pentagon and a pentagram](../assets/twins.svg)

Cover the right-hand picture. On the left, the compass walks around a
circle in five equal steps and returns to the bottom point B. What would
you have to change to draw the star instead?

One answer is to keep the five corners and join every second one.
Another is to keep **all fourteen instructions** and change which
crossing you take. The second answer explains why the two pictures belong
together.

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

## Paper exercise · From a round G to a star

The bar of a compass-drawn G marks a radius. Use it to recover the
starting points above with a compass and an unmarked straightedge.

![A round G, its completed circle and the purple swing that locates P](../assets/g-setup.svg)

**1. Make a round G.** Plant the needle at **O**. Draw most of a circle,
leaving a gap at the upper right. Draw the bar from O to the rightmost
point **C**. That bar is a radius! Use it to finish the circle, then
extend it left through O to **A**. Draw the perpendicular through O and
call the bottom crossing **B**.

Need a perpendicular? Open the compass from A to C. With that same opening,
draw arcs from A and C that cross above and below the circle. Rule a line
through their crossings.

**2. Find M.** Repeat that trick on the shorter stretch **AO**, this time
using AO as your opening. The line through the crossings cuts AO exactly
halfway. Mark that spot **M**.

**3. Swing from M.** Needle on M, pencil on B. Swing up to the right
until the pencil meets the bar. Mark **P** there, between O and C.
Keep B marked: you’ll use it twice in the next step.

![The blue opening BP transferred to the rim, five numbered corners, then a purple star](../assets/g-walk.svg)

**4. Set the opening.** Move the needle to **B** and the pencil to **P**.
Keep this opening for the rest of the walk. Swing to the right until
you hit the original circle. B is corner **1** and this new mark is **2**.
P stays inside the circle; it isn’t a corner.

**5. Walk the rim.** Move the needle to 2. One crossing takes you back
to 1. Choose the other one for **3**. Keep going to **4**, then **5**.
One last step should land on **1**. Join neighbours lightly for the pentagon.

**6. Make the star.** Start at the bottom again. Skip one corner each time:

**1 → 3 → 5 → 2 → 4 → 1**

[Open the G example in Lean](../../Examples/Pentagon.lean). The example
computes the frame and midpoint in coordinates. Its proof `setup` identifies
O, C, M and B as the program inputs; the auxiliary bisectors aren’t part
of the fourteen instructions. `opening` checks BP against the first side.

The diagonal walk in the table runs **1 → 4 → 2 → 5 → 3 → 1**. The proof `same_star` checks that reversing this list gives the path above.

[← Golden cut](golden-cut.md) · [Contents](../README.md) · [Historical reconstruction →](../historical/monas.md)
