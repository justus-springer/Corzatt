module
public import Corzatt.Marking
public import Corzatt.MarkingData

@[expose] public section
namespace Corzatt.Marking

/-- Select lattice points using coordinates from the two-page manuscript. -/
private def mark (ps : List (ℤ × ℤ)) : ℕ :=
  ps.foldl (fun s p => s ||| (1 <<< manuscriptPoints.idxOf p)) 0

private def on (a b c : ℤ) : ℕ :=
  mark (manuscriptPoints.filter fun (x,y) => a*x+b*y == c)

/-- M_A, M_B, and M_E from Table 1. -/
private def mA := mark [(1,7),(1,8),(2,7),(3,4),(4,2),(4,7),(5,0),(5,1),(6,2),(7,3)]
private def mB := mark [(1,7),(2,7),(3,7),(4,7),(4,3),(5,1),(5,2),(6,1),(7,3)]
private def mE := mark [(0,8),(1,8),(3,4),(3,7),(4,2),(4,7),(5,0),(5,1),(6,1),(6,3),(7,3),(7,4)]

private def pivot (ps : List (ℤ × ℤ)) : Step :=
  .choose (.pivot (ps.map fun p => mark [p]))

/-- With A and B both missing, 17, 17 and 13 marks force X₅, C and D₉.
The final ten must be paired. The two pivot points need the same gate. -/
private def neither : List Step :=
  let first := A ||| B ||| mark [(5,0),(5,1),(5,2)]
  let second := B ||| C ||| mark [(1,8),(2,5),(8,5),(7,3)]
  let third := removePoints (A ||| B ||| on 1 1 9 ||| mark [(3,4)]) (mark [(6,5)])
  let pairs := A ||| B ||| mark [(3,4),(3,7)]
  [.choose (.marked first 2), .choose (.marked second 2), .choose (.marked third 2),
   .capacity pairs 2, pivot [(7,4)], .capacity pairs 2, pivot [(4,2)]]

/-- Each of seven lines must hit the omitted seven-point row. Mark its points
of capacity one in addition to the manuscript marks. Each eligible line
then has capacity at most two, and each must attain two. -/
private def oneRow (row marks : ℕ) (gates : List (ℤ × ℤ)) : List Step :=
  let tight := [Step.capacity row 1, Step.capacity marks 2]
  tight ++ gates.flatMap (fun p => [pivot [p]] ++ tight)

private def missingA := oneRow A (mA ||| mark [(2,5),(6,5),(7,5),(8,5)])
  [(3,7),(6,4),(7,4)]
private def missingB := oneRow B (mB ||| mark [(2,6),(3,6),(6,6),(7,6),(8,6)])
  [(1,8),(3,4),(7,4)]

/-- Six lines must partition M_E into pairs. Follow the two alternatives
through (1,7), recomputing tight pairs after each removal. -/
private def missingE : List Step := (List.replicate 6
  [Step.capacity mE 2, pivot [(1,7),(4,4),(4,3),(2,7),(6,2),(5,2)]]).flatten

/-- With C omitted, the line at (0,8) takes at most two of the 17 points.
The four remaining lines are tested by the richest-line counting argument. -/
private def missingC : List Step := [pivot [(0,8)], .capacity full 4] ++ List.replicate 4 (.choose .remaining)

/-- The last four lines partition the remaining twelve points into triples.
Try the manuscript's forcing points in order, skipping those already covered. -/
private def lastFour : List Step := (List.replicate 4
  [Step.capacity full 3, pivot [(3,7),(4,7),(5,1),(4,3)]]).flatten

private abbrev test (plan : List Step) := checkCase plan rows full 8

private theorem noNeither : test neither [] [A,B] = true := by decide +kernel
private theorem noMissingA : test missingA [B] [A] = true := by decide +kernel
private theorem noMissingB : test missingB [A] [B] = true := by decide +kernel
private theorem noMissingE : test missingE [A,B] [E] = true := by decide +kernel
private theorem noMissingC : test missingC [A,B,E] [C] = true := by decide +kernel
private theorem noMissingD : test lastFour [A,B,E,C] [D] = true := by decide +kernel
private theorem noMissingH : test lastFour [A,B,E,C] [H] = true := by decide +kernel
private theorem noMissingF : test lastFour [A,B,E,C] [F] = true := by decide +kernel
private theorem noMissingG : test lastFour [A,B,E,C] [G] = true := by decide +kernel

theorem manuscript_forces (L : Finset ℕ) (hk : L.card ≤ 8) (hr : ∀ l ∈ L, l ∈ rows)
    (hc : ∀ i ∈ pointIndices full, ∃ l ∈ L, i ∈ pointIndices l) : ∀ m ∈ target, m ∈ L := by
  have base : MaskCover rows full 8 L := ⟨hk,hr,hc⟩
  have either : A ∈ L ∨ B ∈ L := by
    by_contra! neg
    exact checkCase_sound noNeither base (by decide) (by simp) (by simpa using neg)
  have a : A ∈ L := by
    by_contra ha
    exact checkCase_sound noMissingA base (by decide) (by simpa using either.resolve_left ha)
      (by simpa using ha)
  have b : B ∈ L := by
    by_contra hb
    exact checkCase_sound noMissingB base (by decide) (by simpa using a) (by simpa using hb)
  have e : E ∈ L := by
    by_contra he
    exact checkCase_sound noMissingE base (by decide) (by simpa using And.intro a b) (by simpa using he)
  have c : C ∈ L := by
    by_contra hc'
    exact checkCase_sound noMissingC base (by decide) (by simp [a,b,e])
      (by simpa using hc')
  have remaining (m : ℕ) (h : test lastFour [A,B,E,C] [m] = true) : m ∈ L := by
    by_contra hn
    exact checkCase_sound h base (by decide) (by simp [a,b,e,c])
      (by simpa using hn)
  have d := remaining _ noMissingD
  have f := remaining _ noMissingF
  have g := remaining _ noMissingG
  have h := remaining _ noMissingH
  simp [target, a,b,c,d,e,f,g,h]

end Corzatt.Marking
