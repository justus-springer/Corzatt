module
public import Corzatt.Basic
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
namespace Corzatt

/-- An integer half-plane a x + b y ≤ c. -/
structure HalfPlane where
  a : ℤ
  b : ℤ
  c : ℤ

def HalfPlane.holds (h : HalfPlane) (p : Point) : Prop := h.a*p 0 + h.b*p 1 ≤ h.c
instance (h : HalfPlane) (p : Point) : Decidable (h.holds p) := Int.decLe ..

theorem HalfPlane.validOnHull (h : HalfPlane) (P : LatticePolygon)
    (vertices : ∀ v ∈ P.generators, h.holds v) {p} (hp : p ∈ P.latticePoints) : h.holds p := by
  let H : Set (Fin 2 → ℝ) := {x | (h.a:ℝ)*x 0 + (h.b:ℝ)*x 1 ≤ h.c}
  have hc : Convex ℝ H := convex_halfSpace_le ⟨fun x y => by simp; ring, fun r x => by simp; ring⟩ _
  have sub : P.carrier ⊆ H := convexHull_min (by
    rintro _ ⟨v,hv,rfl⟩
    change (h.a:ℝ)*(v 0:ℝ)+(h.b:ℝ)*(v 1:ℝ) ≤ h.c
    exact_mod_cast vertices v hv) hc
  have hh := sub hp
  change (h.a:ℝ)*(p 0:ℝ)+(h.b:ℝ)*(p 1:ℝ) ≤ h.c at hh
  exact_mod_cast hh

/-- Nonnegative integral barycentric coordinates with a common denominator. -/
structure TriangleWitness where
  vertex : Fin 3 → Point
  weight : Fin 3 → ℕ

def TriangleWitness.Valid (t : TriangleWitness) (P : LatticePolygon) (p : Point) : Prop :=
  (∀ i, t.vertex i ∈ P.generators) ∧ 0 < ∑ i, t.weight i ∧
    ∀ j, (∑ i, (t.weight i : ℤ) * t.vertex i j) = (∑ i, (t.weight i : ℤ)) * p j

instance TriangleWitness.decidableValid (t : TriangleWitness) (P : LatticePolygon) (p : Point) : Decidable (t.Valid P p) := by
  unfold TriangleWitness.Valid; infer_instance

theorem TriangleWitness.mem (t : TriangleWitness) (P : LatticePolygon) (p : Point)
    (h : t.Valid P p) : p ∈ P.latticePoints := by
  let d : ℝ := ∑ i, (t.weight i : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast h.2.1
  apply mem_convexHull_of_exists_fintype (fun i => (t.weight i:ℝ)/d) (fun i => toReal (t.vertex i))
  · intro i; exact div_nonneg (Nat.cast_nonneg _) hd.le
  · simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; exact mul_inv_cancel₀ hd.ne'
  · intro i; exact ⟨t.vertex i, h.1 i, rfl⟩
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal]
    calc
      _ = (∑ i, (t.weight i : ℝ) * (t.vertex i j : ℝ)) / d := by
        rw [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl
        intro i _; rw [div_eq_mul_inv]; ring
      _ = _ := ?_
    apply (div_eq_iff hd.ne').2
    rw [mul_comm]
    dsimp [d]; exact_mod_cast h.2.2 j

def orientedArea (p q r : Point) : ℤ :=
  (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0)

/-- Fan triangulation from the first vertex, with barycentric weights given by areas. -/
def triangles (vs : List Point) (p : Point) : List TriangleWitness := Id.run do
  let some a := vs.head? | return []
  return (vs.zip vs.tail).map fun (b,c) =>
    ⟨![a,b,c], ![(orientedArea p b c).toNat,(orientedArea p c a).toNat,(orientedArea p a b).toNat]⟩

end Corzatt
