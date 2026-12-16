module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectBoundary

/-!
# Short current paths between terminal SELECT parts

The finite reading of Definition 8.4's distance at most two uses zero,
one or two current ov edges. Endpoint membership is supplied separately;
the intermediate junction in the two-edge case must belong to the allowed
carrier. This predicate keeps the whole current state and the path carrier
separate and does not substitute the ambient uncut ov-distance.

Such a path in a smaller state connects its lower endpoints in one actual
original lower component. If its two endpoints touch terminal SELECT
parts, the original touching atoms and path junctions give a bridge of
length at most four. The terminal condition then identifies those parts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A current-state path with at most two ov edges. Endpoint membership
is supplied by callers; every intermediate junction belongs to L. -/
def proposition1218StageThreeSelectNear (M : RawIncidence)
    (S L : Finset M.Atom) (a b : M.Atom) : Prop :=
  a = b ∨ M.proposition1218OvAdjacentIn S a b ∨
    ∃ m ∈ L, M.proposition1218OvAdjacentIn S a m ∧
      M.proposition1218OvAdjacentIn S m b

/-- A short path in a smaller current state stays in the same actual
original lower component. No post-cut canonical condition is required. -/
theorem p1218_selectNear_component
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {T L : Finset M.Atom} (hTS : T ⊆ U.state) (hL : L ⊆ U.lower)
    {q r : M.Atom} (hq : q ∈ L) (hr : r ∈ L)
    (near : M.proposition1218StageThreeSelectNear T L q r) :
    r ∈ M.proposition1218StageTwoLowerComponent U.state U.lower q := by
  have start : q ∈ M.proposition1218StageTwoLowerComponent U.state U.lower q :=
    p1218_lowerComponent_self (hL hq)
  rcases near with equal | adjacent | ⟨m, hm, first, second⟩
  · subst r
    exact start
  · exact p1218_component_ovNeighbour hpath hno hTS start (hL hr) adjacent
  · have middle := p1218_component_ovNeighbour hpath hno hTS start (hL hm) first
    exact p1218_component_ovNeighbour hpath hno hTS middle (hL hr) second

/-- Terminal parts touched by the endpoints of an actual short carrier
path coincide. The witnesses give literal bridges of lengths two to four. -/
theorem p1218_selectTerminal_part_eq_of_near
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A B : Finset M.Atom} (hA : A ∈ G) (hB : B ∈ G)
    {q r : M.Atom} (hq : q ∈ H) (hr : r ∈ H)
    (left : ∃ a ∈ A, M.proposition1218OvAdjacentIn S a q)
    (right : ∃ b ∈ B, M.proposition1218OvAdjacentIn S r b)
    (near : M.proposition1218StageThreeSelectNear S H q r) : A = B := by
  classical
  rcases near with equal | adjacent | ⟨m, hm, first, second⟩
  · subst r
    exact p1218_selectTerminal_part_eq family terminal hA hB hq left right
  · by_contra different
    obtain ⟨a, ha, adjacentLeft⟩ := left
    obtain ⟨b, hb, adjacentRight⟩ := right
    have aH := (family.1 A hA).2.1 ha
    have bH := (family.1 B hB).2.1 hb
    let bridge : M.proposition1218StageThreeSelectBridge S H G 3 :=
      { left := A
        right := B
        left_mem := hA
        right_mem := hB
        distinct := different
        node := fun i => if i.val = 0 then a else if i.val = 1 then q
          else if i.val = 2 then r else b
        node_mem := by
          intro i
          split_ifs
          · exact aH
          · exact hq
          · exact hr
          · exact bH
        adjacent := by
          intro i
          have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
            have bound := i.isLt
            omega
          rcases cases with zero | one | two
          · simpa [zero] using adjacentLeft
          · simpa [one] using adjacent
          · simpa [two] using adjacentRight
        first := by simpa using ha
        last := by simpa using hb }
    exact terminal ⟨3, by omega, ⟨bridge⟩⟩
  · by_contra different
    obtain ⟨a, ha, adjacentLeft⟩ := left
    obtain ⟨b, hb, adjacentRight⟩ := right
    have aH := (family.1 A hA).2.1 ha
    have bH := (family.1 B hB).2.1 hb
    let bridge : M.proposition1218StageThreeSelectBridge S H G 4 :=
      { left := A
        right := B
        left_mem := hA
        right_mem := hB
        distinct := different
        node := fun i => if i.val = 0 then a else if i.val = 1 then q
          else if i.val = 2 then m else if i.val = 3 then r else b
        node_mem := by
          intro i
          split_ifs
          · exact aH
          · exact hq
          · exact hm
          · exact hr
          · exact bH
        adjacent := by
          intro i
          have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
            have bound := i.isLt
            omega
          rcases cases with zero | one | two | three
          · simpa [zero] using adjacentLeft
          · simpa [one] using first
          · simpa [two] using second
          · simpa [three] using adjacentRight
        first := by simpa using ha
        last := by simpa using hb }
    exact terminal ⟨4, by omega, ⟨bridge⟩⟩

end Boltzmann.Molecule.RawIncidence
