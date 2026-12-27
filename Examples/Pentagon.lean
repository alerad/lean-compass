import Compass.Ink

/-! From a round capital G to a pentagram. The bar runs from O to C.
The setup uses coordinates; the compass program starts at the golden cut. -/
namespace Examples.Pentagon
open Compass Ink

def O : Point F := ⟨0,0⟩
def C : Point F := ⟨1,0⟩
def rim := Circle.through O C
def bowl : CircularArc F := ⟨rim, ⟨3/5,4/5⟩, C, .counterclockwise⟩
def A : Point F := ⟨2*O.x-C.x,2*O.y-C.y⟩
def bottom : Point F := ⟨O.x+(C.y-O.y),O.y-(C.x-O.x)⟩
def M := Compass.Point.mid A O

theorem setup :
    bowl.Valid ∧ rim.On A ∧ rim.On bottom ∧
    [.pt O, .pt C, .pt M, .pt bottom] = pentGivens := by decide +kernel

def walk := [bottom,V1,V2,V3,V4,bottom]
def skip := [walk[0],walk[2],walk[4],walk[1],walk[3],walk[5]]

/-- The side walk, read every second vertex, reverses the diagonal walk. -/
theorem same_star :
    skip = (walk.map (fun p => p.map Pent.tau)).reverse := by
  decide +kernel

def letter := (draw bowl + Ink.segment O C).purple.width 5
def axes := (Ink.segment A C + Ink.segment bottom ⟨0,1⟩).gray.dashed
def nameAt (p : Point F) (s : String) := (draw p).label s
def frame := draw rim + axes + nameAt O "O" + nameAt A "A" + nameAt bottom "B"
def swing : CircularArc F := ⟨Circle.through M bottom, bottom, PF, .counterclockwise⟩

theorem opening : swing.Valid ∧ dist2 bottom PF = dist2 bottom V1 := by
  decide +kernel

def cut := frame + nameAt M "M" + (draw swing).purple.width 3 + nameAt PF "P" +
  (Ink.segment M bottom).gray + (Ink.segment bottom PF).blue.width 3
def numbered := figure [nameAt bottom "1",nameAt V1 "2",nameAt V2 "3",
  nameAt V3 "4",nameAt V4 "5"]
def outline := (Figure.polyline walk).blue.width 3
def star := (Figure.polyline skip).purple.width 3
def setupPlate := stages [("The letter G",letter),("Complete the circle",frame),
  ("Swing from M",cut)]
def walkPlate := stages [("Transfer BP",(draw rim + (Ink.segment bottom PF).blue +
  nameAt PF "P" + nameAt bottom "B" + (Ink.segment bottom V1).blue.width 3 + nameAt V1 "2")),
  ("Walk five steps",draw rim + outline + numbered),
  ("Skip one each time",(draw rim + outline).gray.width 1 + star + numbered)]

def row (p : Panels Unit) := { p.sheet with cols := 3 }

#draw (row setupPlate)
#draw (row walkPlate)
end Examples.Pentagon

open Examples.Pentagon in
def main : IO Unit := do
  Ink.writeSvg "docs/assets/g-setup.svg" (row setupPlate) {size := 320}
  Ink.writeSvg "docs/assets/g-walk.svg" (row walkPlate) {size := 320}
