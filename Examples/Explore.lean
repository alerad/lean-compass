import Compass.Ink

open Compass

-- Compare 6 (golden cut), 9 (first step) and 17 (return to B).
#explore twinPanels
#explore (pentagonScene.beside pentagonScene.graph).linked
#explore (pentagonScene.dependents 6)
#animate pentReplay with {playback := .once, camera := .fixed ((-3,-3),(3,3))}
#explore goldenScene
-- Select either circle in the final frame. The projected crossings are not in F.
#animate triangleReplay with {playback := .once}
#explore inspectTimeline triangleReplay

-- Same exact drawing, two observers (see twin_projection).
#explore (((drawRun pentOutput).bound 3).beside
  { (drawRun pentOutput).bound 3 with observer := pentTwinObserver }).linked

-- Ink's generic Drawable uses blank reference strings. Supply the actual
-- positions to the same camera for an inspectable static SVG as well.
private structure Plate where
  scene : Ink.Scene ℚ Nat

private instance : Ink.Drawable Plate where
  svg style p := (Ink.Camera.compile p.scene style.size).svg style toString
  bitmap style p := Ink.Drawable.bitmap style p.scene

def main : IO Unit := do
  let sheet : Ink.Sheet Plate :=
    { items := twinPanels.items.map fun (name,s) => (name,⟨s⟩), cols := 2 }
  Ink.writeSvg "docs/assets/twins.svg" sheet { size := 480 }
  Ink.writeAnimatedSvg "docs/assets/pentagon-replay.svg" pentReplay
    {playback := .once, camera := .fixed ((-3,-3),(3,3))}
  Ink.writeAnimatedSvg "docs/assets/refusal.svg" triangleReplay {playback := .once}
