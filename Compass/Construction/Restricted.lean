import Compass.Construction.Basic
import Ink.Geometry.Arc

/-! Arc restrictions select among legal circle crossings, without extending Step. -/
namespace Compass
variable {K : Type} [Field K] [LinearOrder K]

/-- Try both signs of a discriminant root. A tangency appears only once. -/
def arcCrossings (a b : Ink.CircularArc K) (root : K) : List (Point K) :=
  [meetCC a.circle b.circle root, meetCC a.circle b.circle (-root)].dedup.filter
    fun p => decide (a.On p ∧ b.On p)

variable {a b : Ink.CircularArc K} {root : K}

theorem mem_arcCrossings_iff (hn : (radAxis a.circle b.circle).norm2 ≠ 0)
    (hr : root ^ 2 = discCC a.circle b.circle) (p : Point K) :
    p ∈ arcCrossings a b root ↔ a.On p ∧ b.On p := by
  simp only [arcCrossings, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨δ, hδ, rfl⟩ := (on_circle_circle_iff hn p).mp ⟨h.1.1, h.2.1⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hδ.trans hr.symm) with rfl | e
  · exact Or.inl rfl
  · exact Or.inr (congrArg _ e)

/-- The logical crossing allows either sign, independently of the evaluator's flag. -/
theorem arcMeet_stepOK {env : List (Obj K)} {i j : Nat} {p : Point K}
    (hi : getCircle env i = some a.circle) (hj : getCircle env j = some b.circle)
    (hn : (radAxis a.circle b.circle).norm2 ≠ 0) (h : a.On p ∧ b.On p) (pos : Bool) :
    StepOK env (.meetCC i j pos) (.pt p) := by
  obtain ⟨δ, hr, e⟩ := (on_circle_circle_iff hn p).mp ⟨h.1.1, h.2.1⟩
  exact ⟨_, _, δ, hi, hj, hn, hr, congrArg Obj.pt e⟩

end Compass
