import Compass.Construction.Basic

/-! Euclid I.1 requires a square root of three. -/
namespace Compass

variable {K : Type*} [Field K]

/-- Lagrange's identity for the apex: with `|u| = |d| = |u − d|`, the cross product of
`2u − d` and `d` squares to `3|d|⁴`. -/
theorem apex_cross_sq (dx dy ux uy : K) (h₁ : ux ^ 2 + uy ^ 2 = dx ^ 2 + dy ^ 2)
    (h₂ : (ux - dx) ^ 2 + (uy - dy) ^ 2 = dx ^ 2 + dy ^ 2) :
    ((2 * ux - dx) * dy - (2 * uy - dy) * dx) ^ 2 = 3 * (dx ^ 2 + dy ^ 2) ^ 2 := by
  linear_combination
    (2 * (dx ^ 2 + dy ^ 2) - (ux ^ 2 + uy ^ 2 - (dx ^ 2 + dy ^ 2)) +
      ((ux - dx) ^ 2 + (uy - dy) ^ 2 - (dx ^ 2 + dy ^ 2))) * h₁ +
    (2 * (dx ^ 2 + dy ^ 2) + (ux ^ 2 + uy ^ 2 - (dx ^ 2 + dy ^ 2)) -
      ((ux - dx) ^ 2 + (uy - dy) ^ 2 - (dx ^ 2 + dy ^ 2))) * h₂

/-- **If an equilateral triangle over a field has nonzero squared side length, then `3` is a square in that field.** -/
theorem sq_three_of_equilateral {c e X : Point K} (hce : dist2 c e ≠ 0)
    (h₁ : (Circle.through c e).On X) (h₂ : (Circle.through e c).On X) : ∃ r : K, r ^ 2 = 3 := by
  simp only [Circle.On, Circle.through, dist2] at h₁ h₂ hce
  have h := apex_cross_sq (e.x - c.x) (e.y - c.y) (X.x - c.x) (X.y - c.y)
    (by linear_combination h₁) (by linear_combination h₂)
  refine ⟨((2 * (X.x - c.x) - (e.x - c.x)) * (e.y - c.y) - (2 * (X.y - c.y) - (e.y - c.y)) *
    (e.x - c.x)) / ((e.x - c.x) ^ 2 + (e.y - c.y) ^ 2), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hce), h]

/-- Euclid I.1 on the givens `c, e`: the two circles and one of their crossings. -/
def euclidI1 : List Step := [.circle 0 1, .circle 1 0, .meetCC 2 3 true]

/-- Every realization of Euclid I.1 on points at nonzero squared distance makes `3` a square. -/
theorem euclidI1_sq_three {c e : Point K} (hce : dist2 c e ≠ 0) {out : List (Obj K)}
    (h : Realizes euclidI1 [.pt c, .pt e] out) : ∃ r : K, r ^ 2 = 3 := by
  simp only [euclidI1, realizes_cons_iff, realizes_nil_iff] at h
  obtain ⟨o₁, h₁, o₂, h₂, o₃, h₃, -⟩ := h
  obtain ⟨c₁, p₁, hc₁, hp₁, rfl⟩ := h₁
  simp [getPt, Obj.asPt] at hc₁ hp₁; subst hc₁ hp₁
  obtain ⟨c₂, p₂, hc₂, hp₂, rfl⟩ := h₂
  simp [getPt, Obj.asPt] at hc₂ hp₂; subst hc₂ hp₂
  obtain ⟨C, D, δ, hC, hD, hn, hδ, -⟩ := h₃
  simp [getCircle, Obj.asCircle] at hC hD; subst hC hD
  obtain ⟨hX₁, hX₂⟩ := (on_circle_circle_iff hn _).2 ⟨δ, hδ, rfl⟩
  exact sq_three_of_equilateral hce hX₁ hX₂

/-- **Where `3` is not a square, Euclid I.1 has no realization.** -/
theorem euclidI1_impossible (h3 : ¬ ∃ r : K, r ^ 2 = 3) {c e : Point K} (hce : dist2 c e ≠ 0) :
    ¬ ∃ out, Realizes euclidI1 [.pt c, .pt e] out :=
  fun ⟨_, h⟩ => h3 (euclidI1_sq_three hce h)

end Compass
