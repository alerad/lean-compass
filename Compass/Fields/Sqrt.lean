import Mathlib.Data.Rat.Sqrt
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Compass.Construction.Eval

/-!
# Square-root oracles, and how they climb towers

Story: `Compass`.

* `SqrtOracle.ofCandidates`: propose candidates, keep the first that squares correctly. Every
  oracle built this way is sound by checking, so the guessing can be as naive as we like.
* `ratSqrt`: square roots in `ℚ` (`Rat.sqrt`, checked).
* `quadSqrt`: from roots in `K`, roots in `K(√d) = QuadraticAlgebra K d 0`. If
  `(u + v√d)² = a + b√d` then `u² = (a ± √(a² − d b²))/2` and `v = b/(2u)` (or `u = 0` and
  `v² = a/d`). Iterating gives oracles for every tower of quadratic extensions over `ℚ`, which is
  exactly where ruler-and-compass coordinates live.
-/

namespace Compass

variable {K : Type*} [Field K] [DecidableEq K]

/-- An oracle that tries candidate roots and keeps the first correct one. -/
def SqrtOracle.ofCandidates (cands : K → List K) : SqrtOracle K where
  sqrt? x := (cands x).find? fun r => decide (r ^ 2 = x)
  sound {x r} h := by simpa using List.find?_some h

/-- Square roots of rationals. -/
def ratSqrt : SqrtOracle ℚ := .ofCandidates fun x => [Rat.sqrt x]

/-- Square roots in `K(√d)` from square roots in `K`. -/
def quadSqrt (O : SqrtOracle K) (d : K) [Fact (∀ r : K, r ^ 2 ≠ d + 0 * r)] :
    SqrtOracle (QuadraticAlgebra K d 0) :=
  .ofCandidates fun z =>
    let pure : List (QuadraticAlgebra K d 0) :=
      (O.sqrt? (z.re / d)).toList.map fun v => ⟨0, v⟩
    match O.sqrt? (z.re ^ 2 - d * z.im ^ 2) with
    | none => pure
    | some m =>
      ([(z.re + m) / 2, (z.re - m) / 2].filterMap O.sqrt?).map (fun u => ⟨u, z.im / (2 * u)⟩)
        ++ pure

end Compass
