import Compass.Classics.Midpoint
import Compass.Classics.Equilateral

namespace Compass

/- **Euclid's bisection ends in the midpoint, whichever crossings it took.** -/
example {K : Type*} [Field K] [NeZero (2 : K)] {A B : Point K}
    {out : List (Obj K)} (h : Realizes midpointProg [.pt A, .pt B] out) :
    out[8]? = some (.pt (Point.mid A B)) :=
  midpointProg_correct h

/- **If an equilateral triangle over a field has nonzero squared side length, then `3` is a square in that field.** -/
example {K : Type*} [Field K] {c e X : Point K} (hce : dist2 c e ≠ 0)
    (h₁ : (Circle.through c e).On X) (h₂ : (Circle.through e c).On X) : ∃ r : K, r ^ 2 = 3 :=
  sq_three_of_equilateral hce h₁ h₂

#check mid_eq_meetLC
#check euclidI1_impossible
end Compass
