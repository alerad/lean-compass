import Figures.Draw

open Figures Ink

private def emit {α : Type} [Drawable α] (name : String) (a : α) (size := 640) : IO Unit := do
  writeSvg s!"docs/assets/{name}.svg" a {size}
  writePng s!"docs/assets/{name}.png" a {size}

def main : IO Unit := do
  emit "golden-cut" goldenFigure
  emit "pentagon" pentagonFigure
  emit "pentagram" pentagramFigure
  emit "twins-gallery" twins 520
