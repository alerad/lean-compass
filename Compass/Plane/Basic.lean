import Ink.Geometry.Plane

/-! Compatibility names only. Ink owns the exact plane, incidence and scalar maps. -/
namespace Compass

export Ink (Point Line Circle)
abbrev Pt := Ink.Point

export Ink (dist2 dist2_comm Col col_iff_on_through dist2_map col_map_iff)
namespace Point
export Ink.Point (mk x y ext map map_x map_y)
end Point
namespace Pt
export Ink.Point (mk ext map_x map_y)
end Pt
namespace Line
export Ink.Line (mk a b c ext On norm2 through on_through_left on_through_right
  norm2_through map map_a map_b map_c through_map norm2_map on_map_iff)
end Line
namespace Circle
export Ink.Circle (mk center r2 ext On through compass on_through map map_center
  map_r2 through_map compass_map on_map_iff)
end Circle
end Compass
