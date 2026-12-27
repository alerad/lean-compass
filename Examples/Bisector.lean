import Compass.Ink

open Compass.Bisector

#animate story with { fps := 12, playback := .once, camera := .fixed ((-6,-6),(6,6)) }

def main : IO Unit :=
  Ink.writeAnimatedSvg "docs/assets/bisector.svg" story
    { fps := 12, playback := .once, camera := .fixed ((-6,-6),(6,6)), style := {size := 480} }
