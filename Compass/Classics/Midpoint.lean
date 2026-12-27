import Compass.Construction.Builder

/-!
# The midpoint, over any field

Story: `Compass`.

Euclid's bisection: the circles about `A` through `B` and about `B` through `A` cross twice; the
line through the two crossings meets `AB` at the midpoint.

* `Point.mid`, `mid_eq_meetLC`: the midpoint is the foot of the radical axis, `meetLC` at `δ = 0`.
* `midpointProg`, `midpointProg_correct`: **every** realization from `[A, B]` ends in the
  midpoint, in any field of characteristic `≠ 2`, whichever crossings the steps took. Where the
  crossings live (here `K(√3·|AB|)`) does not matter: the statement quantifies over realizations,
  so it holds in every field where the construction can be carried out.
-/

namespace Compass

variable {K : Type*} [Field K]

/-- The midpoint of two points. -/
def Point.mid (A B : Point K) : Point K := ⟨(A.x + B.x) / 2, (A.y + B.y) / 2⟩

theorem mid_eq_meetLC [NeZero (2 : K)] {A B : Point K}
    (hN : (radAxis (Circle.through A B) (Circle.through B A)).norm2 ≠ 0) :
    Point.mid A B = meetLC (radAxis (Circle.through A B) (Circle.through B A))
      (Circle.through A B) 0 := by
  rw [norm2_radAxis] at hN
  simp only [Circle.through, dist2] at hN
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero two_ne_zero two_ne_zero
  have hd : (B.x - A.x) ^ 2 + (B.y - A.y) ^ 2 ≠ 0 := by
    intro h; apply hN; rw [h, mul_zero]
  ext
  · simp only [Point.mid, meetLC, radAxis, Circle.through, dist2, Line.offset, Line.norm2]
    field_simp
    ring
  · simp only [Point.mid, meetLC, radAxis, Circle.through, dist2, Line.offset, Line.norm2]
    field_simp
    ring

/-- Bisect `AB` (givens at positions `0, 1`; the midpoint lands at position `8`). -/
def midpointProg : List Step :=
  [.circle 0 1, .circle 1 0, .meetCC 2 3 true, .meetCC 2 3 false, .line 4 5, .line 0 1,
    .meetLL 6 7]

theorem midpoint_compiles : Build.compile 2 (Build.midpoint ⟨0⟩ ⟨1⟩) = midpointProg := rfl

theorem midpointProg_correct [NeZero (2 : K)] {A B : Point K} {out : List (Obj K)}
    (h : Realizes midpointProg [.pt A, .pt B] out) : out[8]? = some (.pt (Point.mid A B)) := by
  simp only [midpointProg, realizes_cons_iff, realizes_nil_iff] at h
  obtain ⟨o2, h2, o3, h3, o4, h4, o5, h5, o6, h6, o7, h7, o8, h8, rfl⟩ := h
  obtain ⟨c, p, hc, hp, rfl⟩ := h2
  simp [getPt, Obj.asPt] at hc hp; subst hc hp
  obtain ⟨c, p, hc, hp, rfl⟩ := h3
  simp [getPt, Obj.asPt] at hc hp; subst hc hp
  obtain ⟨C, D, δ, hC, hD, hN, -, rfl⟩ := h4
  simp [getCircle, Obj.asCircle] at hC hD; subst hC hD
  obtain ⟨C, D, ε, hC, hD, -, -, rfl⟩ := h5
  simp [getCircle, Obj.asCircle] at hC hD; subst hC hD
  obtain ⟨p, q, hp, hq, -, rfl⟩ := h6
  simp [getPt, Obj.asPt] at hp hq; subst hp hq
  obtain ⟨p, q, hp, hq, -, rfl⟩ := h7
  simp [getPt, Obj.asPt] at hp hq; subst hp hq
  obtain ⟨M, N, hM, hN', hdet, rfl⟩ := h8
  simp [getLine, Obj.asLine] at hM hN'; subst hM hN'
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, Obj.pt.injEq]
  symm
  apply eq_meetLL hdet
  · rw [← col_iff_on_through, mid_eq_meetLC hN]
    exact col_meetLC hN δ ε 0
  · rw [← col_iff_on_through]
    simp only [Col, Point.mid]
    field_simp
    ring

def IsMidpoint (a b p : Point K) : Prop := p = Point.mid a b

theorem midpointProg_isMidpoint [NeZero (2 : K)] {A B : Point K} {out : List (Obj K)}
    (h : Realizes midpointProg [.pt A, .pt B] out) :
    ∃ p, out[8]? = some (.pt p) ∧ IsMidpoint A B p :=
  ⟨_, midpointProg_correct h, rfl⟩

namespace Pt
export Compass.Point (mid)
end Pt
end Compass
