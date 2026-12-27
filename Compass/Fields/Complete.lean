import Compass.Construction.Complete
import Compass.Fields.Pent

/-!
# The square-root oracles are complete

Story: `Compass`.

`quadSqrt` guesses, then checks, so it is sound by construction (`Sqrt`). Here: **it never misses
a root**. If `(u + v√d)² = a + b√d` then `a² − d b² = (u² − d v²)²` is a square in `K`, so a
complete oracle for `K` finds some `m = ±(u² − d v²)`, and `u²` is one of `(a ± m)/2`; its root
`u'` gives the candidate `u' + (b / 2u')√d`, whose square is `a + b√d` whichever sign `u'` has.
When `u = 0` the candidate is `√(a/d)·√d`. Completeness climbs every quadratic tower, as
soundness does.

* `ofCandidates_isSome`: a candidate oracle answers whenever some candidate is a root.
* `ratSqrt_complete`: `Rat.sqrt` finds every rational square root.
* `quadSqrt_complete`: **complete in `K` gives complete in `K(√d)`.**
* `Q5.oracle_complete`, `Pent.oracle_complete`: the oracles of `ℚ(√5)` and of the pentagon field
  `ℚ(√5)(sin 36°)` are complete, so with `eval_eq_none_iff` **the next step is impossible at the reached
  prefix** on refusal. Other choices at earlier crossings may still allow a realization.
-/

namespace Compass

variable {K : Type*} [Field K] [DecidableEq K]

theorem ofCandidates_isSome {cands : K → List K} {x r : K} (hr : r ∈ cands x) (h : r ^ 2 = x) :
    ((SqrtOracle.ofCandidates cands).sqrt? x).isSome := by
  simp only [SqrtOracle.ofCandidates, List.find?_isSome]
  exact ⟨r, hr, by simpa using h⟩

/-- **`Rat.sqrt` finds every rational square root.** -/
theorem ratSqrt_complete : ratSqrt.Complete := by
  intro x r hr
  refine ofCandidates_isSome (List.mem_singleton_self _) ?_
  rw [sq, ← Rat.exists_mul_self]
  exact ⟨r, by rw [← hr, sq]⟩

/-- **A complete oracle for `K` climbs to a complete oracle for `K(√d)`.** -/
theorem quadSqrt_complete {O : SqrtOracle K} (hO : O.Complete) (d : K)
    [Fact (∀ r : K, r ^ 2 ≠ d + 0 * r)] (h2 : (2 : K) ≠ 0) : (quadSqrt O d).Complete := by
  intro z w hw
  have hd : d ≠ 0 := by
    intro h
    exact (Fact.out : ∀ r : K, r ^ 2 ≠ d + 0 * r) 0 (by simp [h])
  have hre : z.re = w.re ^ 2 + d * w.im ^ 2 := by
    rw [← hw, sq, QuadraticAlgebra.re_mul]; ring
  have him : z.im = 2 * w.re * w.im := by
    rw [← hw, sq, QuadraticAlgebra.im_mul]; ring
  -- the discriminant `a² − d b² = (u² − d v²)²` has a root `m = ±(u² − d v²)`
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
    (hO (r := w.re ^ 2 - d * w.im ^ 2) (x := z.re ^ 2 - d * z.im ^ 2)
      (by rw [hre, him]; ring))
  have hm2 := O.sound hm
  simp only [quadSqrt, SqrtOracle.ofCandidates, List.find?_isSome, hm, List.mem_append,
    List.mem_map, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false,
    Option.mem_toList, decide_eq_true_eq]
  by_cases hu : w.re = 0
  · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1
      (hO (r := w.im) (x := z.re / d) (by rw [hre, hu]; field_simp; ring))
    have hv2 := O.sound hv'
    refine ⟨⟨0, v'⟩, Or.inr ⟨v', hv', rfl⟩, ?_⟩
    rw [hre, hu] at hv2
    field_simp at hv2
    ext
    · rw [sq, QuadraticAlgebra.re_mul, hre, hu]; linear_combination hv2
    · rw [sq, QuadraticAlgebra.im_mul, him, hu]; ring
  · have hpm : m = w.re ^ 2 - d * w.im ^ 2 ∨ m = -(w.re ^ 2 - d * w.im ^ 2) := by
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      rw [hm2, hre, him]; ring
    -- so `u²` is one of the two halves, and its root `u'` gives a candidate
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 (hO (r := w.re) (x := w.re ^ 2) rfl)
    have hu2 := O.sound hu'
    have hu0 : u' ≠ 0 := by
      rintro rfl; apply hu; simpa using hu2.symm
    refine ⟨⟨u', z.im / (2 * u')⟩, Or.inl ⟨u', ⟨w.re ^ 2, ?_, hu'⟩, rfl⟩, ?_⟩
    · rcases hpm with rfl | rfl
      · left; rw [hre]; field_simp; ring
      · right; rw [hre]; field_simp; ring
    · ext
      · rw [sq, QuadraticAlgebra.re_mul, hre, him]
        simp only
        field_simp
        linear_combination (u' ^ 2 - d * w.im ^ 2) * hu2
      · rw [sq, QuadraticAlgebra.im_mul, him]
        simp only
        field_simp
        ring

/-- **The oracle of `ℚ(√5)` finds every square root that exists.** -/
theorem Q5.oracle_complete : Q5.oracle.Complete :=
  quadSqrt_complete ratSqrt_complete 5 two_ne_zero

/-- **The oracle of the pentagon field finds every square root that exists.** -/
theorem Pent.oracle_complete : Pent.oracle.Complete :=
  quadSqrt_complete Q5.oracle_complete S2 (by decide +kernel)

end Compass
