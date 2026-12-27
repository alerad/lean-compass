import Compass.Classics.Midpoint
import Compass.Classics.Equilateral
import Headline

namespace Compass

/-- **Euclid's bisection ends in the midpoint, whichever crossings it took.** -/
headline midpointProg_correct {K : Type*} [Field K] [NeZero (2 : K)] {A B : Point K}
    {out : List (Obj K)} (h : Realizes midpointProg [.pt A, .pt B] out) :
    out[8]? = some (.pt (Point.mid A B))

/-- **An equilateral apex over any field makes `3` a square.** -/
headline sq_three_of_equilateral {K : Type*} [Field K] {c e X : Point K} (hce : dist2 c e ≠ 0)
    (h₁ : (Circle.through c e).On X) (h₂ : (Circle.through e c).On X) : ∃ r : K, r ^ 2 = 3

#headlines [mid_eq_meetLC, euclidI1_impossible]
end Compass
