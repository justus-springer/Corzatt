module
public import Corzatt.MarkingData
public import Corzatt.Polygon
public import Corzatt.Lines

@[expose] public section
namespace Corzatt.Marking

/-- Two sample points determine the rational line of a secant mask. -/
def rowLine (m : ℕ) : Line ℚ :=
  match m.bitIndices with
  | i :: j :: _ => joiningLine (rowPoint i) (rowPoint j)
  | _ => .vertical 0

/-- The six edges of hexagon A. -/
private def edges : List HalfPlane :=
  [⟨-1,-1,-3⟩, ⟨-1,-2,-5⟩, ⟨0,-1,0⟩, ⟨7,-2,42⟩, ⟨1,0,8⟩, ⟨-5,8,24⟩]

/-- The 35 listed points are exactly the lattice points of hexagon A. -/
theorem mem_latticePoints {p : Point} :
    p ∈ Examples.hexagonA.latticePoints ↔ ∃ i ∈ pointIndices full, rowPoint i = p := by
  constructor
  · intro hp
    have box : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 → (∀ h ∈ edges, h.holds (pt x y)) →
        ∃ i ∈ pointIndices full, rowPoint i = pt x y := by decide +kernel
    have hold : ∀ h ∈ edges, h.holds p := fun h hh =>
      h.validOnHull _ ((by decide +kernel : ∀ h ∈ edges, ∀ v ∈ Examples.hexagonA.generators,
        h.holds v) h hh) hp
    have eta : pt (p 0).toNat (p 1).toNat = p := by
      simp [edges, HalfPlane.holds] at hold
      ext i; fin_cases i <;> simp [pt] <;> omega
    rw [← eta] at hold ⊢
    simp [edges, HalfPlane.holds, pt] at hold
    exact box _ (by omega) _ (by omega) (by simpa [edges, HalfPlane.holds, pt])
  · rintro ⟨i, hi, rfl⟩
    have allInside : ∀ j ∈ pointIndices full,
        ∃ t ∈ triangles (Examples.hexagonAVertices.map fun (x,y) => pt x y) (rowPoint j),
          t.Valid Examples.hexagonA (rowPoint j) := by decide +kernel
    obtain ⟨t, _, ht⟩ := allInside i hi
    exact t.mem _ _ ht

theorem distinctPoints : ∀ i ∈ pointIndices full, ∀ j ∈ pointIndices full, i ≠ j →
    rowPoint i ≠ rowPoint j := by decide +kernel

private theorem allSingletons : ∀ i ∈ pointIndices full, 2^i ∈ rows := by decide +kernel

private theorem allPairs : ∀ i ∈ pointIndices full, ∀ j ∈ pointIndices full, i ≠ j →
    ∃ m ∈ rows, i ∈ pointIndices m ∧ j ∈ pointIndices m := by decide +kernel

theorem rowIncidences : ∀ m ∈ rows, 2 ≤ m.bitIndices.length →
    ∀ i ∈ pointIndices full, i ∈ pointIndices m ↔ (rowLine m).hits (rowPoint i) := by decide +kernel

/-- A real line through two points of a mask is the line of that mask. -/
theorem eq_rowLine {m i j : ℕ} {l : Line ℝ} (hm : m ∈ rows) (hi : i ∈ pointIndices full)
    (hj : j ∈ pointIndices full) (hij : i ≠ j) (im : i ∈ pointIndices m) (jm : j ∈ pointIndices m)
    (li : l.hits (rowPoint i)) (lj : l.hits (rowPoint j)) :
    (∀ u ∈ pointIndices full, u ∈ pointIndices m ↔ (rowLine m).hits (rowPoint u)) ∧ l = (rowLine m).toReal := by
  have inc := rowIncidences m hm (Finset.one_lt_card.mpr ⟨i, im, j, jm, hij⟩)
  exact ⟨inc, Line.eq_of_two_points (distinctPoints i hi j hj hij) li lj
    (((rowLine m).hits_toReal _).2 ((inc i hi).1 im))
    (((rowLine m).hits_toReal _).2 ((inc j hj).1 jm))⟩

/-- The catalogue realizes the exact incidence set of every real line meeting a lattice point. -/
theorem represented (l : Line ℝ) (nonempty : ∃ i ∈ pointIndices full, l.hits (rowPoint i)) :
    ∃ m ∈ rows, ∀ i ∈ pointIndices full, i ∈ pointIndices m ↔ l.hits (rowPoint i) := by
  classical
  obtain ⟨i, hi, hit⟩ := nonempty
  by_cases second : ∃ j ∈ pointIndices full, i ≠ j ∧ l.hits (rowPoint j)
  · obtain ⟨j, hj, hij, hjl⟩ := second
    obtain ⟨m, hm, im, jm⟩ := allPairs i hi j hj hij
    obtain ⟨inc, rfl⟩ := eq_rowLine hm hi hj hij im jm hit hjl
    exact ⟨m, hm, fun u hu => (inc u hu).trans ((rowLine m).hits_toReal _).symm⟩
  · refine ⟨2^i, allSingletons i hi, fun j hj => ?_⟩
    have singleton : (j ∈ pointIndices (2^i)) ↔ j = i := by
      change j ∈ (2^i : ℕ).bitIndices ↔ _
      simp
    rw [singleton]
    exact ⟨fun e => e ▸ hit, fun h => by
      by_contra ne
      exact second ⟨j, hj, Ne.symm ne, h⟩⟩

end Corzatt.Marking
