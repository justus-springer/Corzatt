module
public import Corzatt.Examples

@[expose] public section
namespace Corzatt

/-- Five slopes suffice at the minimum line count for every lattice polygon. -/
def FiveSlopeConjecture : Prop := SlopeConjecture 5

/-- A single bound on the number of slopes suffices for all lattice polygons. -/
def BoundedSlopeConjecture : Prop := ∃ d : ℕ, SlopeConjecture d

/-- An invertible affine transformation of the integer lattice carries the lattice points of
    one polygon onto those of the other. -/
def LatticeEquivalent (P Q : LatticePolygon) : Prop :=
  ∃ g : Point ≃ᵃ[ℤ] Point, g '' P.latticePoints = Q.latticePoints

/-- The twelve listed polygons are exactly the four-slope counterexamples, up to
    affine lattice equivalence. -/
def TwelveExceptionsConjecture : Prop :=
  ∀ P : LatticePolygon, P.IsNondegenerate →
    ((∃ n : ℕ, ¬ AtBudget P n 4) ↔
      ∃ Q ∈ Examples.examples, LatticeEquivalent P Q)

end Corzatt
