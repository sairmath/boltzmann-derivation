module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectTrace
public import Boltzmann.Molecule.Cutting.OvAdjacentIn

/-!
# Original ports are isolated from deletions in other terminal SELECT parts

Two distinct terminal parts cannot meet the same segment while it is intact
in the state used by SELECT: their atoms would give a literal one-edge bridge.
Consequently deleting any subset of the other parts preserves intactness at
every smaller original state, and preserves the full original port form.

Already broken segments may meet several parts. Their decorations agree by
the existing both-broken theorem, including every C and O port. The port's
owner need not survive in the smaller state. All comparisons use the same
original incidence; no native cut model or new execution relation is involved.
Whole-family run rebasing and the Four bound remain subsequent consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem selectTerminal_no_common_intact_segment
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A B : Finset M.Atom} (partA : A ∈ G) (partB : B ∈ G)
    (distinct : A ≠ B) {e : M.Edge} (intact : M.SegmentIntact S e)
    {a b : M.Atom} (inA : a ∈ A) (inB : b ∈ B)
    (onA : a ∈ M.segmentAtoms e) (onB : b ∈ M.segmentAtoms e) : False := by
  classical
  have different : a ≠ b := by
    intro same
    exact (Finset.disjoint_left.mp (family.2 A partA B partB distinct))
      (same ▸ inA) inB
  have adjacent : M.proposition1218OvAdjacentIn S a b :=
    M.ovParentIn_or_of_common_segment hpath intact onA onB different
  let node : Fin (1 + 1) → M.Atom := fun i => if i.val = 0 then a else b
  let bridge : M.proposition1218StageThreeSelectBridge S H G 1 :=
    { left := A
      right := B
      left_mem := partA
      right_mem := partB
      distinct := distinct
      node := node
      node_mem := by
        intro i
        dsimp [node]
        split
        · exact (family.1 A partA).2.1 inA
        · exact (family.1 B partB).2.1 inB
      adjacent := by
        intro i
        have zero : i = 0 := Subsingleton.elim i 0
        subst i
        exact adjacent
      first := by simpa [node] using inA
      last := by simpa [node] using inB }
  exact terminal ⟨1, by decide, ⟨bridge⟩⟩

/-- Deleting atoms in other terminal SELECT parts preserves both segment
intactness and the complete original form at every port of this part, even
after arbitrary earlier deletions within the original SELECT state. -/
theorem p1218_selectTerminal_otherParts_port_isolation
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {V R : Finset M.Atom} (inside : V ⊆ S)
    (removed : R ⊆ (G.erase A).biUnion id)
    {p : M.Port} (owner : M.portAtom p ∈ A) :
    (M.SegmentIntact (V \ R) (M.portEdge p) ↔
      M.SegmentIntact V (M.portEdge p)) ∧
    M.portForm (V \ R) p = M.portForm V p := by
  classical
  have intact : M.SegmentIntact (V \ R) (M.portEdge p) ↔
      M.SegmentIntact V (M.portEdge p) := by
    constructor
    · exact fun live => live.mono Finset.sdiff_subset
    · intro live b onSegment
      refine Finset.mem_sdiff.mpr ⟨live onSegment, ?_⟩
      intro deleted
      obtain ⟨B, member, inB⟩ := Finset.mem_biUnion.mp (removed deleted)
      have other := Finset.mem_erase.mp member
      exact selectTerminal_no_common_intact_segment hpath family terminal
        part other.2 other.1.symm (live.mono inside) owner inB
        (M.portAtom_mem_segmentAtoms p) onSegment
  refine ⟨intact, ?_⟩
  by_cases live : M.SegmentIntact V (M.portEdge p)
  · exact (M.portForm_of_intact (intact.mpr live)).trans
      (M.portForm_of_intact live).symm
  · exact M.portForm_eq_of_both_broken (fun h => live (intact.mp h)) live

end Boltzmann.Molecule.RawIncidence
