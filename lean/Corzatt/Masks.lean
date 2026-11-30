module
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Corzatt

/-- Integer masks name finite sets of lattice points; bit i represents point i. -/
def pointIndices (m : ℕ) : Finset ℕ := ⟨m.bitIndices, Nat.bitIndices_nodup⟩

@[simp] theorem mem_pointIndices {i m : ℕ} : i ∈ pointIndices m ↔ m.testBit i = true :=
  Nat.mem_bitIndices

theorem pointIndices_and (a b : ℕ) :
    pointIndices (a &&& b) = pointIndices a ∩ pointIndices b := by
  ext; simp [Nat.testBit_and]

def removePoints (a b : ℕ) := a ^^^ (a &&& b)

theorem pointIndices_remove (a b : ℕ) :
    pointIndices (removePoints a b) = pointIndices a \ pointIndices b := by
  ext i
  simp only [removePoints, mem_pointIndices, Nat.testBit_xor, Nat.testBit_and, Finset.mem_sdiff]
  cases a.testBit i <;> cases b.testBit i <;> decide

end Corzatt
