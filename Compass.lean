/- Field-generic constructions on Ink’s exact plane. No graphics or field towers. -/
import Compass.Meet
import Compass.Construction
import Compass.Classics
import Compass.MotionComparison

/-! Every declaration of the library uses only `propext`, `Classical.choice`, `Quot.sound`. -/
open Lean in
meta def Compass.checkAxioms : CoreM Unit := do
  let header := (← getEnv).header
  let mut checked := false
  for mod in header.moduleNames, data in header.moduleData do
    if (`Compass).isPrefixOf mod then
      for decl in data.constNames do
        checked := true
        for ax in ← collectAxioms decl do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl} depends on {ax}"
  unless checked do throwError "No Compass declarations found"

run_cmd Lean.Elab.Command.liftCoreM do
  Compass.checkAxioms
  for decl in [``Compass.cross_sq, ``Compass.on_radAxis_iff, ``Compass.norm2_radAxis,
      ``Compass.eval_sound, ``Compass.eval_eq_none_iff, ``Compass.SqrtOracle.eq_none_iff,
      ``Compass.SqrtOracle.isSome_iff, ``Compass.eval_singleton_eq_none_iff,
      ``Compass.evalStep_isSome_iff, ``Compass.realizes_nil_iff, ``Compass.realizes_cons_iff,
      ``Compass.Realizes.length_eq, ``Compass.evalStep_sound] do
    if (← Lean.collectAxioms decl).contains ``Classical.choice then
      throwError "{decl} depends on choice"
