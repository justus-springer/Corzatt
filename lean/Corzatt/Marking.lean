module
public import Corzatt.Masks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Cast.Basic

@[expose] public section
namespace Corzatt.Marking

/-- A cover of the lattice points by at most k of the listed incidence masks. -/
structure MaskCover (allowed : List ℕ) (s k : ℕ) (L : Finset ℕ) : Prop where
  budget : L.card ≤ k
  allowedRows : ∀ l ∈ L, l ∈ allowed
  cover : ∀ i ∈ pointIndices s, ∃ l ∈ L, i ∈ pointIndices l

/-- Popcount by `%` and `/`, which the kernel evaluates natively, unlike `bitIndices`.
Beyond `t` bits it falls back to Mathlib's definition, so it is correct for all naturals. -/
def bitCount : ℕ → ℕ → ℕ
  | 0, n => n.bitIndices.length
  | t+1, n => if n = 0 then 0 else n % 2 + bitCount t (n / 2)

private theorem bitCount_eq (t n : ℕ) : bitCount t n = n.bitIndices.length := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    by_cases hn : n = 0
    · simp [bitCount, hn]
    rw [bitCount, ite_eq_right hn, ih]
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [h, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one]; omega

def count (m : ℕ) := bitCount 35 m

theorem count_eq (m : ℕ) : count m = (pointIndices m).card := bitCount_eq 35 m

theorem MaskCover.mass {rows s k L} (h : MaskCover rows s k L) (f : ℕ)
    (hf : pointIndices f ⊆ pointIndices s) :
    count f ≤ ∑ l ∈ L, count (l &&& f) := by
  simp only [count_eq, pointIndices_and]
  calc
    _ ≤ (L.biUnion fun l => pointIndices l ∩ pointIndices f).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨l, hl, hit⟩ := h.cover i (hf hi)
      exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_inter.mpr ⟨hit, hi⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

theorem MaskCover.after {rows s k L l} (h : MaskCover rows s (k+1) L) (hl : l ∈ L) :
    MaskCover rows (removePoints s l) k (L.erase l) := by
  refine ⟨?_,fun m hm => h.allowedRows m (Finset.mem_erase.mp hm).2,?_⟩
  · rw [Finset.card_erase_of_mem hl]; have := h.budget; omega
  · intro i hi
    rw [pointIndices_remove] at hi
    obtain ⟨his, hin⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨m, hm, hit⟩ := h.cover i his
    exact ⟨m, Finset.mem_erase.mpr ⟨fun e => hin (e ▸ hit), hm⟩, hit⟩

/-- Richness on a fixed set of marks, a preferred point that is still
uncovered, or richness on the entire remaining set. -/
inductive Focus where
  | marked (mask limit : ℕ)
  | pivot (masks : List ℕ)
  | remaining

def Focus.choose (g : Focus) (s k : ℕ) : ℕ × ℕ :=
  match g with
  | .marked m b => (s &&& m, b)
  | .pivot ms => (s &&& ((ms.find? fun m => s &&& m != 0).getD (1 <<< s.bitIndices.headD 0)), 0)
  | .remaining => (s, (count s - 1) / k)

theorem Focus.subset (g : Focus) (s k : ℕ) : pointIndices (g.choose s k).1 ⊆ pointIndices s := by
  cases g with
  | remaining => exact Finset.Subset.rfl
  | _ => simp [choose, pointIndices_and]

inductive Step where
  | choose (g : Focus)
  | capacity (marks cap : ℕ)

/-- Split on a line meeting more marks than the average allows one to
avoid. If the total capacity is tight, discard every below-capacity line. -/
def refutes : List Step → List ℕ → ℕ → ℕ → Bool
  | [], _, s, k => k == 0 && count s > 0
  | .choose g :: rest, rows, s, k =>
    let (f,t) := g.choose s k
    k*t < count f && rows.all fun l =>
      count (l &&& f) ≤ t || refutes rest rows (removePoints s l) (k-1)
  | .capacity m b :: rest, rows, s, k =>
    let f := s &&& m
    let hit := fun l => count (l &&& f)
    (rows.all fun l => hit l ≤ b) &&
      (k*b < count f || refutes rest (rows.filter fun l => count f ≤ (k-1)*b + hit l) s k)

theorem refutes_sound (plan : List Step) {rows s k L} (h : MaskCover rows s k L)
    (check : refutes plan rows s k = true) : False := by
  induction plan generalizing rows s k L with
  | nil =>
    simp only [refutes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt] at check
    have hz : L = ∅ := Finset.card_eq_zero.mp (by have := h.budget; omega)
    have hm := h.mass s Finset.Subset.rfl
    simp [hz] at hm
    omega
  | cons step rest ih =>
    cases step with
    | choose g =>
      let f := (g.choose s k).1
      let t := (g.choose s k).2
      change (decide (k*t < count f) && rows.all _) = true at check
      simp only [Bool.and_eq_true] at check
      obtain ⟨large, branches⟩ := check
      have large := of_decide_eq_true large
      have total := h.mass f (g.subset s k)
      obtain ⟨l,hl,rich⟩ : ∃ l ∈ L, t < count (l &&& f) := by
        by_contra! none
        have allSmall : (∑ l ∈ L, count (l &&& f)) ≤ L.card*t := by
          simpa using Finset.sum_le_sum none
        exact (not_lt_of_ge (total.trans (allSmall.trans (Nat.mul_le_mul_right t h.budget)))) large
      have hk : 0 < k := (Finset.card_pos.mpr ⟨l,hl⟩).trans_le h.budget
      have child := List.all_eq_true.mp branches l (h.allowedRows l hl)
      change (decide (count (l &&& f) ≤ t) || _) = true at child
      rw [Bool.or_eq_true] at child
      have child' := child.resolve_left (fun e => rich.not_ge (of_decide_eq_true e))
      cases k with
      | zero => omega
      | succ b => exact ih (h.after hl) child'
    | capacity m b =>
      let f := s &&& m
      let hit := fun l => count (l &&& f)
      change ((rows.all fun l => decide (hit l ≤ b)) && _) = true at check
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at check
      obtain ⟨cap,more | tail⟩ := check
      all_goals
        have total := h.mass f (by simp [f, pointIndices_and])
        have onL : ∀ l ∈ L, hit l ≤ b := fun l hl => cap l (h.allowedRows l hl)
        have upper : (∑ l ∈ L, hit l) ≤ k*b := by
          calc
            _ ≤ ∑ _ ∈ L, b := Finset.sum_le_sum onL
            _ ≤ _ := by simpa using Nat.mul_le_mul_right b h.budget
        change count f ≤ ∑ l ∈ L, hit l at total
      · exact (not_lt_of_ge (total.trans upper)) more
      · apply ih (L := L) _ tail
        refine ⟨h.budget,?_,h.cover⟩
        intro l hl
        apply List.mem_filter.mpr
        refine ⟨h.allowedRows l hl, decide_eq_true ?_⟩
        calc
          count f ≤ ∑ a ∈ L, hit a := total
          _ = (∑ a ∈ L.erase l, hit a) + hit l := (Finset.sum_erase_add _ _ hl).symm
          _ ≤ (L.erase l).card*b + hit l := by
            apply Nat.add_le_add_right
            calc
              _ ≤ ∑ _ ∈ L.erase l, b := Finset.sum_le_sum fun a ha =>
                onL a (Finset.mem_erase.mp ha).2
              _ = _ := by simp
          _ ≤ (k-1)*b + hit l := by
            rw [Finset.card_erase_of_mem hl]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right b (Nat.sub_le_sub_right h.budget 1)) _

/-- Remove lines known to belong to the cover, one at a time. -/
def uncovered (s : ℕ) : List ℕ → ℕ
  | [] => s
  | m :: ms => uncovered (removePoints s m) ms

theorem MaskCover.strip {rows s k L} (h : MaskCover rows s k L) (used : List ℕ)
    (distinct : used.Nodup) (take : ∀ m ∈ used, m ∈ L) :
    ∃ E, MaskCover rows (uncovered s used) (k - used.length) E := by
  induction used generalizing s k L with
  | nil => exact ⟨L,h⟩
  | cons m ms ih =>
    have hml : m ∈ L := take _ (by simp)
    have hk := (Finset.card_pos.mpr ⟨m,hml⟩).trans_le h.budget
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hne, nd⟩ := List.nodup_cons.mp distinct
      have take' : ∀ l ∈ ms, l ∈ L.erase m := fun l hl =>
        Finset.mem_erase.mpr ⟨fun e => hne (e ▸ hl), take l (List.mem_cons_of_mem _ hl)⟩
      simpa [uncovered] using ih (h.after hml) nd take'

/-- Check a branch of the argument with prescribed and excluded lines. -/
def checkCase (plan : List Step) (rows : List ℕ) (s k : ℕ) (used omitted : List ℕ) : Bool :=
  refutes plan (rows.filter fun m => !omitted.contains m) (uncovered s used) (k-used.length)

theorem checkCase_sound {plan rows s k used omitted L}
    (ok : checkCase plan rows s k used omitted = true) (base : MaskCover rows s k L)
    (nd : used.Nodup) (take : ∀ m ∈ used, m ∈ L) (skip : ∀ m ∈ omitted, m ∉ L) : False := by
  have kept : MaskCover (rows.filter fun m => !omitted.contains m) s k L := by
    refine ⟨base.budget,?_,base.cover⟩
    intro m hm
    exact List.mem_filter.mpr ⟨base.allowedRows m hm, by
      simpa using (show m ∉ omitted from fun he => skip m he hm)⟩
  obtain ⟨E,hE⟩ := kept.strip used nd take
  exact refutes_sound plan hE ok

end Corzatt.Marking
