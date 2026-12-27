import Mathlib.NumberTheory.Real.Irrational
import Compass.Fields.Sqrt

/-!
# The golden field `ℚ(√5)`

Story: `Compass`.

* `Q5`: `ℚ(√5)` as Mathlib's `QuadraticAlgebra ℚ 5 0` (`⟨a, b⟩ = a + b√5`), a field because `5`
  is not a rational square (`not_sq_five`). It is computable and has decidable equality, so facts
  about constructions over it can be checked by `decide +kernel` (no extra axioms).
* `Q5.sqrt5`, `Q5.phi`, `Q5.phi_sq`: `√5` and the golden ratio, `φ² = φ + 1`.
* `Q5.oracle`: square roots in `Q5` (by `quadSqrt` over `ratSqrt`).
* `Q5.conj`, `Q5.conj_mk`, `Q5.conj_conj`: the Galois conjugation `√5 ↦ −√5`, a ring map, so
  `Realizes.map Q5.conj` turns every construction over `Q5` into its twin.
-/

namespace Compass

/-- `ℚ(√5)`: `⟨a, b⟩ = a + b√5`. -/
abbrev Q5 := QuadraticAlgebra ℚ 5 0

theorem not_sq_five : ∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r := by
  intro r h
  have h5 : Irrational (√(5 : ℕ)) := Nat.Prime.irrational_sqrt (by decide)
  apply h5
  refine ⟨|r|, ?_⟩
  rw [zero_mul, add_zero] at h
  have : ((|r| : ℚ) : ℝ) ^ 2 = 5 := by push_cast; rw [sq_abs]; exact_mod_cast h
  push_cast
  rw [← this, Real.sqrt_sq (by positivity)]
  simp

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r) := ⟨not_sq_five⟩

namespace Q5

/-- `√5`. -/
def sqrt5 : Q5 := ⟨0, 1⟩

/-- The golden ratio `(1 + √5)/2`. -/
def phi : Q5 := ⟨1 / 2, 1 / 2⟩

theorem phi_sq : phi ^ 2 = phi + 1 := by decide +kernel

/-- Square roots in `ℚ(√5)`. -/
def oracle : SqrtOracle Q5 := quadSqrt ratSqrt 5

/-- The Galois conjugation `√5 ↦ −√5`. -/
def conj : Q5 →+* Q5 := starRingEnd Q5

@[simp] theorem conj_mk (a b : ℚ) : conj ⟨a, b⟩ = ⟨a, -b⟩ := by
  ext <;> simp [conj, starRingEnd_apply]

theorem conj_conj (z : Q5) : conj (conj z) = z := by
  cases z; simp

end Q5

end Compass

