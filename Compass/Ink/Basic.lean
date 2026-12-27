import Compass.Construction.Transport
import Ink.Figure

namespace Compass
variable {K L : Type}

/-- Forget the construction role, without changing coordinates. -/
def Obj.geometry : Obj K → Ink.Geometry K
  | .pt p => .point p
  | .line l => .line l
  | .circle c => .circle c

instance : Ink.ToFigure K (Obj K) := ⟨fun o => Ink.mark o.geometry⟩

private def indexed (out : List (Obj K)) (n : Nat) : Ink.Figure K Nat :=
  Ink.figure ((out.zipIdx n).map fun (o, i) => (Ink.draw o).ref i)

/-- Givens come first, followed by one mark per construction step. -/
def drawRun (out : List (Obj K)) : Ink.Figure K Nat :=
  indexed out 0

section
variable [Field K] [Field L] (f : K →+* L)

@[simp] theorem Obj.geometry_map (o : Obj K) :
    (o.map f).geometry = o.geometry.map f := by cases o <;> rfl

@[simp] theorem draw_obj_map (o : Obj K) :
    (Ink.draw o).mapScalars f = Ink.draw (o.map f) := by cases o <;> rfl

/-- Transport the objects or the figure: even the selection keys agree. -/
theorem drawRun_map (out : List (Obj K)) :
    (drawRun out).mapScalars f = drawRun (out.map (Obj.map f)) := by
  suffices ∀ n, (indexed out n).mapScalars f = indexed (out.map (Obj.map f)) n from this 0
  induction out with
  | nil => intro; rfl
  | cons o os ih =>
    intro n
    change ((Ink.draw o).ref n + indexed os (n+1)).mapScalars f =
      (Ink.draw (o.map f)).ref n + indexed (os.map (Obj.map f)) (n+1)
    rw [Ink.Figure.map_add, ih]
    cases o <;> rfl

end

@[simp] theorem drawRun_references (out : List (Obj K)) :
    (drawRun out).references = List.range out.length := by
  rw [List.range_eq_range']
  suffices ∀ n, (indexed out n).references = List.range' n out.length from this 0
  induction out with
  | nil => intro; rfl
  | cons o os ih =>
    intro n
    change ((Ink.draw o).ref n + indexed os (n+1)).references = _
    have one : ((Ink.draw o).ref n).references = [n] := by cases o <;> rfl
    unfold Ink.Figure.references at *
    rw [Ink.Figure.marks_add, List.flatMap_append, one, ih]
    rfl

end Compass
