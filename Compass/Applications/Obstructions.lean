import Compass.Classics.Equilateral
import Compass.Fields.Complete

namespace Compass
namespace Pent

/-- **`3` is not a square in the pentagon field**: the complete oracle refuses it. -/
theorem not_sq_three : ¬ ∃ r : F, r ^ 2 = 3 :=
  (SqrtOracle.eq_none_iff oracle_complete 3).1 (by decide +kernel)

/-- `−1` is not a square in the pentagon field. -/
theorem not_sq_neg_one : ¬ ∃ r : F, r ^ 2 = -1 :=
  (SqrtOracle.eq_none_iff oracle_complete (-1)).1 (by decide +kernel)

/-- Distinct points of the pentagon plane are at nonzero squared distance. -/
theorem dist2_ne_zero {p q : Point F} (h : p ≠ q) : dist2 p q ≠ 0 := by
  intro h0
  simp only [dist2] at h0
  by_cases hy : q.y - p.y = 0
  · have hx : q.x - p.x = 0 := by
      rw [hy] at h0; simpa using h0
    exact h (Point.ext (by linear_combination -hx) (by linear_combination -hy))
  · exact not_sq_neg_one ⟨(q.x - p.x) / (q.y - p.y), by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]; linear_combination h0⟩

/-- **The pentagon field has no equilateral triangles.** -/
theorem no_equilateral {c e X : Point F} (hce : c ≠ e) :
    ¬ ((Circle.through c e).On X ∧ (Circle.through e c).On X) :=
  fun ⟨h₁, h₂⟩ => not_sq_three (sq_three_of_equilateral (dist2_ne_zero hce) h₁ h₂)

/-- **Every oracle refuses Euclid I.1 over the pentagon field**, for all distinct givens. -/
theorem euclidI1_refused (O : SqrtOracle F) {c e : Point F} (hce : c ≠ e) :
    eval O euclidI1 [.pt c, .pt e] = none := by
  cases h : eval O euclidI1 [.pt c, .pt e] with
  | none => rfl
  | some out =>
    exact (euclidI1_impossible not_sq_three (dist2_ne_zero hce) ⟨out, eval_sound O h⟩).elim

/-- The unit circles about `(0, 0)` and `(1, 0)` would meet at sixth roots of unity: refused,
as computed. -/
theorem sixth_roots_refused : eval oracle euclidI1 [.pt ⟨0, 0⟩, .pt ⟨1, 0⟩] = none := by
  decide +kernel

end Pent

end Compass
