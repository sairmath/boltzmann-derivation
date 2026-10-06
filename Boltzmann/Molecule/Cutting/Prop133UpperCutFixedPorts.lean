module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeFirstMark
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge

/-!
# Actual new fixed ports after cutting the whole original upper layer

Lower no-bottom geometry survives this cut. Every newly fixed port has
an intact original upper-crossing witness. Two such ports have different
particle lines in both C and O cases, and no-repeat gives different upper
witnesses. Thus two new fixed ports force the original M2 predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Cutting the entire upper carrier creates no C-bottom fixed end on
the original lower carrier. -/
theorem p133_noBottom_lower_after_upper_cut
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower) :
    M.NoCBottomFixedEndIn U.lower U.lower := by
  intro p member kind side fixed
  obtain ⟨b, original, removed, parent, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom path (proposition1217_lower_subset_state U)
      kind side member (noBottom p member kind side) fixed
  have upper : b ∈ U.upper :=
    (Finset.mem_union.mp (U.union_eq.symm ▸ original)).resolve_right removed
  exact p1218_not_ovParentIn_lower_upper path noReverse member upper parent

/-- A newly fixed port after the upper cut supplies an intact original
segment with an actual original upper atom on it. -/
theorem p133_upper_cut_newly_fixed_witness
    {U : M.proposition1217UD} {n : M.Atom} {p : M.Port}
    (newly : p ∈ M.newlyFixedPortsAt U.state U.lower n) :
    M.SegmentIntact U.state (M.portEdge p) ∧ n ∈ M.segmentAtoms (M.portEdge p) ∧
      ∃ x ∈ U.upper, x ∈ M.segmentAtoms (M.portEdge p) := by
  obtain ⟨intact, _broken, x, segment, original, removed⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt (proposition1217_lower_subset_state U) newly
  have owner := (M.mem_newlyFixedPortsAt _ _ _ _).mp newly |>.1
  have upper : x ∈ U.upper :=
    (Finset.mem_union.mp (U.union_eq.symm ▸ original)).resolve_right removed
  exact ⟨intact, owner ▸ M.portAtom_mem_segmentAtoms p, x, upper, segment⟩

/-- New fixed ports at one retained atom have distinct particle lines:
C-ports are top by lower MONO, while broken O fixed ports are bottom. -/
theorem p133_upper_cut_newly_fixed_line_injective
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {U : M.proposition1217UD} (noBottom : M.NoCBottomFixedEndIn U.lower U.lower)
    {n : M.Atom} (lower : n ∈ U.lower) {p q : M.Port}
    (hp : p ∈ M.newlyFixedPortsAt U.state U.lower n)
    (hq : q ∈ M.newlyFixedPortsAt U.state U.lower n)
    (line : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q)) : p = q := by
  have ownerP := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp |>.1
  have ownerQ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hq |>.1
  have sides : M.portSide p = M.portSide q := by
    cases kind : M.atomKind n with
    | C =>
        have side (r : M.Port) (member : r ∈ M.newlyFixedPortsAt U.state U.lower n) :
            M.portSide r = .top := by
          obtain ⟨owner, _old, fixed⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp member
          cases side : M.portSide r with
          | top => rfl
          | bottom => exact False.elim (noBottom r (owner ▸ lower) (owner ▸ kind) side fixed)
        exact (side p hp).trans (side q hq).symm
    | O =>
        have side (r : M.Port) (member : r ∈ M.newlyFixedPortsAt U.state U.lower n) :
            M.portSide r = .bottom := by
          obtain ⟨owner, _old, fixed⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp member
          have broken := (M.exists_cut_atom_of_mem_newlyFixedPortsAt
            (proposition1217_lower_subset_state U) member).2.1
          cases side : M.portSide r with
          | bottom => rfl
          | top =>
              rw [M.portForm_of_broken_oAtom_top broken (owner ▸ kind) side] at fixed
              exact False.elim (EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj fixed))
        exact (side p hp).trans (side q hq).symm
  exact M.port_eq_of_same_atom_side_line path acyclic (ownerP.trans ownerQ.symm) sides line

/-- Two actual new fixed ports after the upper cut force the original
M2 atom, with two original lines and two distinct original upper witnesses. -/
theorem p133_upper_cut_two_new_fixed_is_twoConnection
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (noTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (lower : n ∈ U.lower)
    (count : 2 ≤ (M.newlyFixedPortsAt U.state U.lower n).card) :
    n ∈ M.proposition132LowerTwoConnections U := by
  classical
  obtain ⟨p, hp, q, hq, different⟩ := Finset.one_lt_card.mp (by omega :
    1 < (M.newlyFixedPortsAt U.state U.lower n).card)
  have currentNoBottom := p133_noBottom_lower_after_upper_cut path noReverse noBottom
  have lines : M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q) := fun line =>
    different (p133_upper_cut_newly_fixed_line_injective path acyclic currentNoBottom lower hp hq line)
  obtain ⟨ip, np, x, upperX, xp⟩ := p133_upper_cut_newly_fixed_witness hp
  obtain ⟨iq, nq, y, upperY, yq⟩ := p133_upper_cut_newly_fixed_witness hq
  have distinct : x ≠ y := by
    intro equal
    have differentAtoms : n ≠ x := fun same =>
      Finset.disjoint_left.mp U.disjoint_parts (same.symm ▸ upperX) lower
    have sameSegment := noTwo n x differentAtoms (M.portEdge p) (M.portEdge q)
      np xp nq (equal.symm ▸ yq)
    exact lines (M.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment)
  exact (p132_mem_lowerTwoConnections U n).mpr
    ⟨lower, M.portEdge p, M.portEdge q, lines, x, upperX, y, upperY, distinct, ip, iq, np, xp, nq, yq⟩

end Boltzmann.Molecule.RawIncidence
