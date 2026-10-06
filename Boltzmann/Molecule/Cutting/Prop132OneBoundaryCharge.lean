module

public import Boltzmann.Molecule.Cutting.Prop132InitialChargeableBound
public import Boltzmann.Molecule.Cutting.Prop132BoundaryCounts

/-!
# The original M1 and P1 terms from the same complete upper loop

The outside neighbours of the currently broken original label family
are both intact and chargeable. The same-run loss accounting bounds their
number. Source M1 label injectivity and the original auxiliary forest
boundary count then give the first two terms of the original charge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A crossing label at an original M2 atom belongs to the fixed full
M1/M2 source family. -/
theorem p132_lower_two_label_mem_crossing
    {U : M.proposition1217UD} {n : M.Atom}
    (selected : n ∈ M.proposition132LowerTwoConnections U) {label : M.MaximalOvSegment}
    (member : label ∈ M.proposition1218StageThreeUpperCrossingSegments U {n}) :
    label ∈ M.proposition132CrossingLabels U := by
  obtain ⟨e, he, equal⟩ := Finset.mem_image.mp member
  obtain ⟨_, intact, a, singleton, onSegment, crossing⟩ := Finset.mem_filter.mp he
  have connection : a ∈ M.proposition132Connections U :=
    (Finset.mem_singleton.mp singleton).symm ▸ Finset.mem_union_right _ selected
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, intact, a, connection, onSegment, crossing⟩, equal⟩

/-- Outside neighbours of the actual broken original labels are intact
and already chargeable at the displayed whole state. -/
theorem p132_broken_neighbors_intact_chargeable
    (source : M.proposition1217UD) (S : Finset M.Atom) :
    M.proposition132NeighborSegments source
        (M.proposition132CrossingLabels source \ M.proposition132IntactLabels source S) ⊆
      M.proposition132IntactLabels source S ∩ M.proposition132ChargeableLabels source S := by
  intro label member
  obtain ⟨inUnion, outside⟩ := Finset.mem_sdiff.mp member
  obtain ⟨n, boundary, atAtom⟩ := Finset.mem_biUnion.mp inUnion
  obtain ⟨selected, touches, _⟩ := Finset.mem_filter.mp boundary
  obtain ⟨other, otherMember⟩ := touches
  obtain ⟨otherAtAtom, otherBroken⟩ := Finset.mem_inter.mp otherMember
  have original := p132_lower_two_label_mem_crossing selected atAtom
  have intact : label ∈ M.proposition132IntactLabels source S := by
    by_contra broken
    exact outside (Finset.mem_sdiff.mpr ⟨original, broken⟩)
  exact Finset.mem_inter.mpr ⟨intact, Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨original, n, selected, atAtom, other, otherAtAtom, (Finset.mem_sdiff.mp otherBroken).2⟩)⟩

/-- The same actual upper Run bounds original M1 atoms and original P1
edges, with the actual initially broken label count as the only loss.
The P2 time-order contribution is separate. -/
theorem p132_upper_loop_one_boundary_bounds
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (R : M.proposition1217Run) (start : R.start = U.state) (remaining : R.remaining = V.state)
    (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    (finalUpper : V.upper = source.upper ∩ V.state) (empty : V.upper = ∅) :
    let broken := M.proposition132CrossingLabels source \ M.proposition132IntactLabels source U.state
    (M.proposition132LowerOneConnections source).card ≤ 2 * (R.fourCount + R.thirtyThreeACount) + broken.card ∧
      (M.proposition132BoundaryTwoConnections source broken).card ≤
        2 * (R.fourCount + R.thirtyThreeACount) + broken.card := by
  classical
  intro broken
  have oneBound := p132_upper_loop_intact_one_labels_bound path acyclic regular noTwo top bottom
    R start remaining trace sourceCanonical canonical subset upper lower finalUpper empty
  have oneCount := p132_lower_one_card_le_labels path acyclic regular noTwo top bottom
    sourceCanonical.1.2.2.2.2 sourceCanonical.2.2
  have brokenOne : M.proposition132OneConnectionLabels source \ M.proposition132IntactLabels source U.state ⊆ broken := by
    intro label member
    obtain ⟨one, absent⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨p132_one_labels_subset_crossing source one, absent⟩
  have lostOneBound := Finset.card_le_card brokenOne
  have partition := Finset.card_sdiff_add_card_inter (M.proposition132OneConnectionLabels source)
    (M.proposition132IntactLabels source U.state)
  rw [Finset.inter_comm] at partition
  have neighbors := p132_broken_neighbors_intact_chargeable source U.state
  have neighborEligible : M.proposition132NeighborSegments source broken ⊆
      M.proposition132ChargeableLabels source U.state := neighbors.trans Finset.inter_subset_right
  have neighborIntact : M.proposition132NeighborSegments source broken ⊆
      M.proposition132IntactLabels source U.state := neighbors.trans Finset.inter_subset_left
  have neighborBound := p132_upper_loop_initial_chargeable_bound path acyclic regular noTwo top bottom
    R start remaining trace sourceCanonical canonical subset upper lower finalUpper empty _ neighborEligible
  rw [Finset.inter_eq_right.mpr neighborIntact] at neighborBound
  have boundary := p132_boundary_twoConnections_card_le path noTwo top hbond sourceCanonical.1.2.1
    sourceCanonical.1.2.2.2.2 broken
  exact ⟨by omega, by omega⟩

end Boltzmann.Molecule.RawIncidence
