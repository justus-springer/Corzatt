module
public import Corzatt.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Corzatt

def Line.toReal : Line ℚ → Line ℝ
  | .vertical x => .vertical x
  | .graph m b => .graph m b

/-- The rational line through two integer points. -/
def joiningLine (p q : Point) : Line ℚ :=
  let a := q 1 - p 1
  let b := p 0 - q 0
  if b = 0 then .vertical (p 0) else .graph (-(a:ℚ)/b) ((a*p 0+b*p 1:ℤ)/(b:ℚ))

theorem Line.hits_toReal (l : Line ℚ) (p : Point) : l.toReal.hits p ↔ l.hits p := by
  cases l <;> simp only [Line.toReal, Line.hits] <;> norm_cast

theorem Line.slope_toReal (l : Line ℚ) :
    l.toReal.slope = l.slope.map (fun x : ℚ => (x:ℝ)) := by cases l <;> rfl

/-- Two distinct lattice points determine at most one real line, including verticals. -/
theorem Line.eq_of_two_points {p q : Point} (hne : p ≠ q) {l r : Line ℝ}
    (lp : l.hits p) (lq : l.hits q) (rp : r.hits p) (rq : r.hits q) : l = r := by
  have neBoth (hx : (p 0 : ℝ) = q 0) (hy : (p 1 : ℝ) = q 1) : False := by
    apply hne; ext i; fin_cases i
    · exact_mod_cast hx
    · exact_mod_cast hy
  cases l with
  | vertical a =>
    cases r with
    | vertical b => exact congrArg Line.vertical (lp.symm.trans rp)
    | graph m b =>
      change (_:ℝ) = a at lp lq
      change (_:ℝ) = m * _ + b at rp rq
      have hx := lp.trans lq.symm
      exact (neBoth hx (by rw [rp,rq,hx])).elim
  | graph m b =>
    cases r with
    | vertical a =>
      change (_:ℝ) = a at rp rq
      change (_:ℝ) = m * _ + b at lp lq
      have hx := rp.trans rq.symm
      exact (neBoth hx (by rw [lp,lq,hx])).elim
    | graph n c =>
      change (_:ℝ) = m * _ + b at lp lq
      change (_:ℝ) = n * _ + c at rp rq
      have hx : (p 0 : ℝ) ≠ q 0 := fun e => neBoth e (by rw [lp,lq,e])
      have prod : (m-n) * ((p 0 : ℝ)-q 0) = 0 := by linarith only [lp,lq,rp,rq, mul_sub m (p 0 : ℝ) (q 0 : ℝ), mul_sub n (p 0 : ℝ) (q 0 : ℝ), sub_mul m n ((p 0 : ℝ)-q 0)]
      have hmn := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hx))
      subst n
      exact congrArg (Line.graph m) (by linarith only [lp,rp])

end Corzatt
