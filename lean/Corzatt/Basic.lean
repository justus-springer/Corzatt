module
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Corzatt

abbrev Point := Fin 2 → ℤ

/-- A lattice polygon is presented by a finite set of integer generators. -/
structure LatticePolygon where
  generators : Finset Point

def toReal (p : Point) : Fin 2 → ℝ := fun i => p i

def LatticePolygon.carrier (P : LatticePolygon) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (toReal '' (P.generators : Set Point))

/-- All lattice points in the closed polygon, including its boundary. -/
def LatticePolygon.latticePoints (P : LatticePolygon) : Set Point := toReal ⁻¹' P.carrier

/-- Every affine line in the plane is vertical or the graph of an affine function. -/
inductive Line (K : Type*) where
  | vertical (x : K)
  | graph (slope intercept : K)
  deriving DecidableEq

def Line.slope {K} : Line K → Option K
  | .vertical _ => none
  | .graph m _ => some m

/-- Incidence with an integer point. The coefficient field is independent of the lattice. -/
def Line.hits {K} [Ring K] (l : Line K) (p : Point) : Prop :=
  match l with
  | .vertical a => (p 0 : K) = a
  | .graph m b => (p 1 : K) = m * (p 0 : K) + b

instance {K} [Ring K] [DecidableEq K] (l : Line K) (p : Point) : Decidable (l.hits p) := by
  cases l <;> unfold Line.hits <;> infer_instance

def Covers (C : Finset (Line ℝ)) (S : Set Point) : Prop :=
  ∀ p ∈ S, ∃ l ∈ C, l.hits p

noncomputable def slopes (C : Finset (Line ℝ)) : Finset (Option ℝ) := by
  classical exact C.image Line.slope

/-- At budget n, every cover can be replaced by a cover using at most d slopes. -/
def AtBudget (P : LatticePolygon) (n d : ℕ) : Prop :=
  (∃ C : Finset (Line ℝ), C.card ≤ n ∧ Covers C P.latticePoints) →
    ∃ C : Finset (Line ℝ), C.card ≤ n ∧ (slopes C).card ≤ d ∧ Covers C P.latticePoints

/-- The polygon contains three noncollinear lattice points. -/
def LatticePolygon.IsNondegenerate (P : LatticePolygon) : Prop :=
  ¬ ∃ l : Line ℝ, Covers {l} P.latticePoints

/-- Whenever n lines cover a polygon's lattice points, n lines in at most d directions suffice. -/
def SlopeConjecture (d : ℕ) : Prop :=
  ∀ P : LatticePolygon, P.IsNondegenerate → ∀ n : ℕ, AtBudget P n d

/-- Corzatt's original four-slope conjecture. -/
def CorzattConjecture : Prop := SlopeConjecture 4

end Corzatt
