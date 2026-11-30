module
public import Corzatt.Basic

@[expose] public section
namespace Corzatt

def pt (x y : ℤ) : Point := ![x,y]

def polygon (vs : List (ℤ × ℤ)) : LatticePolygon :=
  ⟨(vs.map (fun (x,y) => pt x y)).toFinset⟩

namespace Examples

/-- The counterexample used in the kernel proof. -/
def hexagonAVertices : List (ℤ × ℤ) :=
  [(0,3), (1,2), (5,0), (6,0), (8,7), (8,8)]

def hexagonA : LatticePolygon := polygon hexagonAVertices

/-- The twelve polygons in the same coordinates and order as `counterexamples.json`. -/
def examples : List LatticePolygon := List.map polygon [
  -- Hexagon A
  hexagonAVertices,
  -- Hexagon B
  [(0,8), (3,3), (5,0), (6,1), (9,5), (1,8)],
  -- Pentagon
  [(0,0), (11,3), (11,4), (9,9), (8,11)],
  -- A0
  [(0,0), (1,0), (8,2), (11,3), (11,4), (7,11), (6,10)],
  -- A1
  [(0,0), (1,0), (5,1), (11,3), (11,4), (7,11), (6,10)],
  -- A2
  [(0,0), (2,0), (11,3), (11,4), (7,11), (6,10)],
  -- A3
  [(0,0), (1,0), (6,1), (11,3), (11,4), (7,11), (6,10)],
  -- A4
  [(0,0), (2,0), (6,1), (11,3), (11,4), (7,11), (6,10)],
  -- B0
  [(0,0), (11,3), (11,4), (9,9), (8,11), (7,11), (1,2)],
  -- B1
  [(0,0), (11,3), (11,4), (9,9), (8,11), (7,11), (2,4)],
  -- B2
  [(0,0), (11,3), (11,4), (8,12), (7,11), (1,2)],
  -- B3
  [(0,0), (11,3), (11,4), (8,12), (7,11), (2,4)]]

end Examples
end Corzatt
