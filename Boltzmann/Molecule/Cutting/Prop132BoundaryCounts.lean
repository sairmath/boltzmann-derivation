module

public import Boltzmann.Molecule.Cutting.Prop132TwoConnectionLabels

/-!
# Proposition 13.2: original auxiliary boundary and outside edge counts

M2 atoms are the original auxiliary edge identities. The boundary atoms
have a crossing label in the displayed family and another outside it;
their outside labels define its actual neighbour set. Restricting the
original incidence forest gives |P1| <= |L1| + |N(L1)|. Internal edges and
the remaining P2 partition the source edge identities without duplication.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Original M2 edge identities crossing the displayed segment family. -/
noncomputable def proposition132BoundaryTwoConnections (M : RawIncidence)
    (U : M.proposition1217UD) (labels : Finset M.MaximalOvSegment) : Finset M.Atom := by
  classical
  exact (M.proposition132LowerTwoConnections U).filter fun a =>
    (M.proposition1218StageThreeUpperCrossingSegments U {a} ∩ labels).Nonempty ∧
      ¬ M.proposition1218StageThreeUpperCrossingSegments U {a} ⊆ labels

/-- The actual outside neighbours of a segment family, through its M2
boundary edges; original maximal-segment labels are kept. -/
noncomputable def proposition132NeighborSegments (M : RawIncidence)
    (U : M.proposition1217UD) (labels : Finset M.MaximalOvSegment) : Finset M.MaximalOvSegment := by
  classical
  exact (M.proposition132BoundaryTwoConnections U labels).biUnion
    (fun a => M.proposition1218StageThreeUpperCrossingSegments U {a}) \ labels

/-- The first inequality in (13.2) follows from the actual lower forest,
after restricting to the boundary atoms and their two endpoint families. -/
theorem p132_boundary_twoConnections_card_le
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (labels : Finset M.MaximalOvSegment) :
    (M.proposition132BoundaryTwoConnections U labels).card ≤
      labels.card + (M.proposition132NeighborSegments U labels).card := by
  classical
  have inside : M.proposition132BoundaryTwoConnections U labels ⊆
      M.proposition132InternalTwoConnections U (labels ∪ M.proposition132NeighborSegments U labels) := by
    intro a member
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    intro label atAtom
    by_cases old : label ∈ labels
    · exact Finset.mem_union_left _ old
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a, member, atAtom⟩, old⟩)
  exact (Finset.card_le_card inside).trans
    ((p132_internal_twoConnections_card_le path noTwo top hbond forest noReverse _).trans
      (Finset.card_union_le _ _))

/-- P2 consists exactly of original M2 edges whose two endpoint labels
avoid the displayed family. This description uses the actual internal and
boundary sets, not an independent partition assumption. -/
theorem p132_outside_twoConnections_iff
    (U : M.proposition1217UD) (labels : Finset M.MaximalOvSegment) (a : M.Atom) :
    a ∈ M.proposition132LowerTwoConnections U \
        (M.proposition132InternalTwoConnections U labels ∪ M.proposition132BoundaryTwoConnections U labels) ↔
      a ∈ M.proposition132LowerTwoConnections U ∧
        ¬ M.proposition1218StageThreeUpperCrossingSegments U {a} ⊆ labels ∧
        M.proposition1218StageThreeUpperCrossingSegments U {a} ∩ labels = ∅ := by
  classical
  simp only [Finset.mem_sdiff, Finset.mem_union, proposition132InternalTwoConnections,
    proposition132BoundaryTwoConnections, Finset.mem_filter]
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.Nonempty]
  tauto

/-- The same original identities give |P1| + |P2| >= |M2| - |L1|,
using the internally proved forest bound for the discarded internal edges. -/
theorem p132_boundary_outside_cover
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (labels : Finset M.MaximalOvSegment) :
    let internal := M.proposition132InternalTwoConnections U labels
    let boundary := M.proposition132BoundaryTwoConnections U labels
    let outside := M.proposition132LowerTwoConnections U \ (internal ∪ boundary)
    (M.proposition132LowerTwoConnections U).card ≤ boundary.card + outside.card + labels.card := by
  classical
  intro internal boundary outside
  have disjoint : Disjoint internal boundary := by
    apply Finset.disjoint_left.mpr
    intro a hi hb
    exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hi).2
  have inside : internal ∪ boundary ⊆ M.proposition132LowerTwoConnections U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have partition := Finset.card_sdiff_add_card_eq_card inside
  rw [Finset.card_union_of_disjoint disjoint] at partition
  have count := p132_internal_twoConnections_card_le path noTwo top hbond forest noReverse labels
  change internal.card ≤ labels.card at count
  change outside.card + (internal.card + boundary.card) = _ at partition
  omega

end Boltzmann.Molecule.RawIncidence
