module
public import Corzatt.MarkingForces
public import Corzatt.MarkingGeometry

@[expose] public section
namespace Corzatt.Examples
open Marking

/-- The eight lines, read off from their masks; covers may use arbitrary real lines. -/
def hexagonALines : List (Line ℚ) := target.map rowLine

/-- The eight real lines displayed for hexagon A in the two-page proof. -/
noncomputable def hexagonACover : Finset (Line ℝ) := (hexagonALines.map Line.toReal).toFinset

private theorem line_toReal_injective : Function.Injective Line.toReal := by
  intro l r h
  cases l <;> cases r <;> simp_all [Line.toReal]

theorem hexagonACover_card : hexagonACover.card = 8 := by
  rw [hexagonACover, List.toFinset_map, Finset.card_image_of_injective _ line_toReal_injective]
  decide +kernel

theorem hexagonACover_slopes_card : (slopes hexagonACover).card = 5 := by
  classical
  have cast_inj : Function.Injective (Option.map ((↑) : ℚ → ℝ)) :=
    Option.map_injective Rat.cast_injective
  have same : slopes hexagonACover =
      (hexagonALines.map Line.slope).toFinset.image (Option.map ((↑) : ℚ → ℝ)) := by
    simp only [slopes, hexagonACover, List.toFinset_map, Finset.image_image,
      Function.comp_def, Line.slope_toReal]
  rw [same, Finset.card_image_of_injective _ cast_inj]
  decide +kernel

private theorem targetRows : ∀ m ∈ target, m ∈ rows ∧
    ∃ i ∈ pointIndices full, ∃ j ∈ pointIndices full, i ≠ j ∧ i ∈ pointIndices m ∧ j ∈ pointIndices m := by decide +kernel

theorem hexagonACover_covers : Covers hexagonACover hexagonA.latticePoints := by
  have hits : ∀ i ∈ pointIndices full, ∃ m ∈ target, i ∈ pointIndices m := by decide +kernel
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_latticePoints.1 hp
  obtain ⟨m, hm, um⟩ := hits u hu
  obtain ⟨mr, i, hi, j, hj, hij, im, jm⟩ := targetRows m hm
  have inc := rowIncidences m mr (Finset.one_lt_card.mpr ⟨i, im, j, jm, hij⟩)
  exact ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩),
    ((rowLine m).hits_toReal _).2 ((inc u hu).1 um)⟩

/-- Every cover of the hexagon using at most eight real lines is the displayed cover. -/
theorem hexagonA_unique_cover (C : Finset (Line ℝ)) (hC : Covers C hexagonA.latticePoints)
    (hk : C.card ≤ 8) : C = hexagonACover := by
  classical
  let active := C.filter (fun l => ∃ i ∈ pointIndices full, l.hits (rowPoint i))
  choose mask inRows spec using fun l : {a // a ∈ active} =>
    represented l.1 (Finset.mem_filter.mp l.2).2
  let L := active.attach.image mask
  have bound : L.card ≤ 8 := Finset.card_image_le.trans
    (by simpa using (Finset.card_filter_le C _).trans hk)
  have valid : ∀ m ∈ L, m ∈ rows := by
    intro m hm
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hm
    exact inRows l
  have covers : ∀ i ∈ pointIndices full, ∃ m ∈ L, i ∈ pointIndices m := by
    intro i hi
    obtain ⟨l, hl, hit⟩ := hC _ (mem_latticePoints.2 ⟨i, hi, rfl⟩)
    let a : {a // a ∈ active} := ⟨l, Finset.mem_filter.mpr ⟨hl, i, hi, hit⟩⟩
    exact ⟨mask a, Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, (spec a i hi).2 hit⟩
  refine (Finset.eq_of_subset_of_card_le ?_ (hk.trans_eq hexagonACover_card.symm)).symm
  intro line mem
  obtain ⟨_, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨mr, i, hi, j, hj, hij, im, jm⟩ := targetRows m hm
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (manuscript_forces L bound valid covers m hm)
  obtain ⟨_, eq⟩ := eq_rowLine mr hi hj hij im jm ((spec a i hi).1 (ha ▸ im))
    ((spec a j hj).1 (ha ▸ jm))
  exact eq ▸ (Finset.mem_filter.mp a.2).1

end Corzatt.Examples

namespace Corzatt
open Examples

/-- The lattice points of Hexagon A admit an eight-line cover but none in four directions. -/
theorem not_corzattConjecture : ¬ CorzattConjecture := by
  intro h
  have nondeg : hexagonA.IsNondegenerate := fun ⟨l, hl⟩ => by
    simpa [hexagonACover_card] using congrArg Finset.card (hexagonA_unique_cover {l} hl (by simp))
  obtain ⟨E, hE, hs, cov⟩ := h _ nondeg 8 ⟨_, hexagonACover_card.le, hexagonACover_covers⟩
  rw [hexagonA_unique_cover E cov hE, hexagonACover_slopes_card] at hs
  omega

end Corzatt
