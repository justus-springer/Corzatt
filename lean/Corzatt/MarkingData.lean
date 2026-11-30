module
public import Corzatt.Examples
public import Corzatt.Masks

@[expose] public section

namespace Corzatt.Marking

/-- The manuscript lists the lattice points in the (x,y) frame of its figure. The rotation
and translation (x,y) ↦ (y,8−x) place them in the existing hexagon A. -/
def manuscriptPoints : List (ℤ × ℤ) :=
  [(0,8), (1,7), (1,8), (2,5), (2,6), (2,7), (3,4),
   (3,5), (3,6), (3,7), (4,2), (4,3), (4,4), (4,5),
   (4,6), (4,7), (5,0), (5,1), (5,2), (5,3), (5,4),
   (5,5), (5,6), (6,1), (6,2), (6,3), (6,4), (6,5),
   (6,6), (7,3), (7,4), (7,5), (7,6), (8,5), (8,6)]

def points : List Point := manuscriptPoints.map fun (x,y) => pt y (8-x)

def rowPoint (i : ℕ) : Point := points[i]?.getD (pt 0 0)

/-- Bit i represents the i-th point of the list above. -/
def full : ℕ := 2^35 - 1

/-- Incidence masks of the lines through at least three points. -/
def richRows : List ℕ :=
  [8323072, 17305747, 10873741448, 21747482896, 64512, 34611492, 528482304, 66644, 8652872, 606093824,
   1141903424, 19394987008, 960, 33314, 133280, 8921600, 134234145, 570951680, 1075839234, 1212186624,
   2151678468, 4430235648, 8053063680, 9697492992, 18270453760, 56, 1033, 33032, 67840, 131138,
   135680, 262276, 266496, 4202560, 8392736, 9469952, 17040384, 17842176, 33558536, 35684352,
   67109121, 67117072, 268435969, 269485056, 270536704, 536879106, 537919616, 553779200, 1073758212, 2147500034,
   2181169152, 4295000068, 4297064512, 4328587264, 4362338304, 8594128928, 8657045504, 8858402816, 9135194112, 17179901953,
   17314091008]

/-- Possible nonempty incidence masks of real lines on the 35 lattice points: rich lines,
lines through exactly two points, and arbitrary lines through a single point.
Completeness is checked in MarkingGeometry. -/
def rows : List ℕ :=
  let pairs := (List.range 35).flatMap fun j => (List.range j).map fun i => 2^i + 2^j
  richRows ++ pairs.filter (fun m => richRows.all (m &&& · != m)) ++ (List.range 35).map (2^·)

-- The eight lines of the cover, named as in the manuscript.
abbrev A := 10873741448
abbrev B := 21747482896
abbrev C := 17305747
abbrev D := 606093824
abbrev E := 66644
abbrev F := 133280
abbrev G := 9697492992
abbrev H := 9469952

def target : List ℕ := [A,B,C,D,E,F,G,H]

end Corzatt.Marking
