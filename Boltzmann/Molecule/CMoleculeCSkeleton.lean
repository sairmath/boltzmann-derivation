module

public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Molecule.DeletedClusterGraph

/-!
# The deleted C-skeleton of a C-molecule

If a molecule contains only C-atoms, every maximal ov-segment is a singleton.
Consequently the edges and bonds of its all-O-deleted C-skeleton are exactly
its raw edges and raw bonds.  The lemmas below keep the equivalence on edge
identities, so parallel bonds and loops are not collapsed.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-- A C-molecule has no nontrivial O-serial connectivity. -/
theorem IsCMolecule.sameMaximalOvSegment_iff_eq
    {M : RawIncidence} (hC : M.IsCMolecule) (first second : M.Edge) :
    M.SameMaximalOvSegment first second ↔ first = second := by
  constructor
  · intro hsame
    induction hsame with
    | refl => rfl
    | @tail middle last hbefore hstep ih =>
        rcases hstep with hnext | hnext
        · rcases hnext with ⟨atom, hO, _⟩
          rw [hC atom] at hO
          cases hO
        · rcases hnext with ⟨atom, hO, _⟩
          rw [hC atom] at hO
          cases hO
  · rintro rfl
    exact M.sameMaximalOvSegment_refl first

/-- Every maximal ov-segment edge class of a C-molecule is a singleton. -/
theorem IsCMolecule.maximalOvSegmentEdges_eq_singleton
    {M : RawIncidence} (hC : M.IsCMolecule) (edge : M.Edge) :
    M.maximalOvSegmentEdges edge = {edge} := by
  ext current
  rw [M.mem_maximalOvSegmentEdges, Finset.mem_singleton,
    hC.sameMaximalOvSegment_iff_eq]
  exact eq_comm

/-- Choose the unique raw edge represented by a C-skeleton edge of a
C-molecule. -/
def IsCMolecule.cSkeletonEdgeRepresentative
    {M : RawIncidence} (_hC : M.IsCMolecule)
    (segment : M.CSkeletonEdge) : M.Edge :=
  Classical.choose segment.nonempty

@[simp]
theorem IsCMolecule.cSkeletonEdgeRepresentative_mem
    {M : RawIncidence} (hC : M.IsCMolecule)
    (segment : M.CSkeletonEdge) :
    hC.cSkeletonEdgeRepresentative segment ∈ segment.1 :=
  Classical.choose_spec segment.nonempty

/-- Maximal ov-segments of a C-molecule are exactly raw edge identities. -/
def IsCMolecule.cSkeletonEdgeEquivEdge
    {M : RawIncidence} (hC : M.IsCMolecule) :
    M.CSkeletonEdge ≃ M.Edge where
  toFun := hC.cSkeletonEdgeRepresentative
  invFun := M.maximalOvSegmentOf
  left_inv segment :=
    (M.eq_maximalOvSegmentOf_of_mem segment
      (hC.cSkeletonEdgeRepresentative_mem segment)).symm
  right_inv edge := by
    apply (hC.sameMaximalOvSegment_iff_eq _ _).mp
    exact M.sameMaximalOvSegment_of_mem_maximalOvSegment
      (M.maximalOvSegmentOf edge)
      (hC.cSkeletonEdgeRepresentative_mem
        (M.maximalOvSegmentOf edge))
      (M.mem_maximalOvSegmentOf edge)

@[simp]
theorem IsCMolecule.cSkeletonEdgeEquivEdge_symm_apply
    {M : RawIncidence} (hC : M.IsCMolecule) (edge : M.Edge) :
    hC.cSkeletonEdgeEquivEdge.symm edge = M.maximalOvSegmentOf edge :=
  rfl

/-- On a C-molecule the finite C-atom fiber on one edge side has the same
cardinality as the corresponding port fiber. -/
theorem IsCMolecule.card_cAtomsAtEdgeSide_eq_portsOfEdgeOnSide
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) (edge : M.Edge) (side : Side) :
    (M.cAtomsAtEdgeSide edge side).card =
      (M.portsOfEdgeOnSide edge side).card := by
  have hcLe : (M.cAtomsAtEdgeSide edge side).card ≤ 1 :=
    M.card_cAtomsAtEdgeSide_le_one hpath edge side
  have hpLe : (M.portsOfEdgeOnSide edge side).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro first hfirst second hsecond
    rw [M.mem_portsOfEdgeOnSide] at hfirst hsecond
    exact hpath.eq_port_of_same_edge_on_side
      (hfirst.1.trans hsecond.1.symm) hfirst.2 hsecond.2
  have hnonempty : (M.cAtomsAtEdgeSide edge side).Nonempty ↔
      (M.portsOfEdgeOnSide edge side).Nonempty := by
    constructor
    · rintro ⟨atom, hatom⟩
      rw [M.mem_cAtomsAtEdgeSide] at hatom
      rcases (M.edgeAtAtomOnSide_iff atom.1 side edge).mp hatom with
        ⟨port, _, hside, hedge⟩
      exact ⟨port, (M.mem_portsOfEdgeOnSide edge side port).mpr
        ⟨hedge, hside⟩⟩
    · rintro ⟨port, hport⟩
      rw [M.mem_portsOfEdgeOnSide] at hport
      let atom : M.CAtom := ⟨M.portAtom port, hC (M.portAtom port)⟩
      refine ⟨atom, (M.mem_cAtomsAtEdgeSide edge side atom).mpr ?_⟩
      rw [M.edgeAtAtomOnSide_iff]
      exact ⟨port, rfl, hport.2, hport.1⟩
  by_cases hc : (M.cAtomsAtEdgeSide edge side).Nonempty
  · have hp := hnonempty.mp hc
    have hcPos := Finset.card_pos.mpr hc
    have hpPos := Finset.card_pos.mpr hp
    omega
  · have hp : ¬ (M.portsOfEdgeOnSide edge side).Nonempty := by
      exact fun h => hc (hnonempty.mpr h)
    rw [← Finset.card_pos.not, not_lt] at hc hp
    omega

/-- The oriented representative of a C-skeleton edge in a C-molecule begins
at its unique raw representative. -/
theorem IsCMolecule.orientedCSkeletonEdge_firstEdge
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    (M.orientedCSkeletonEdge hpath segment).firstEdge =
      hC.cSkeletonEdgeRepresentative segment := by
  apply (hC.sameMaximalOvSegment_iff_eq _ _).mp
  exact M.sameMaximalOvSegment_of_mem_maximalOvSegment segment
    (by
      have : (M.orientedCSkeletonEdge hpath segment).firstEdge ∈
          (M.orientedCSkeletonEdge hpath segment).edges.toFinset := by
        simpa using (M.orientedCSkeletonEdge hpath segment).firstEdge_mem
      simpa [M.orientedCSkeletonEdge_toFinset hpath segment] using this)
    (hC.cSkeletonEdgeRepresentative_mem segment)

/-- The oriented representative of a C-skeleton edge in a C-molecule ends
at its unique raw representative. -/
theorem IsCMolecule.orientedCSkeletonEdge_lastEdge
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    (M.orientedCSkeletonEdge hpath segment).lastEdge =
      hC.cSkeletonEdgeRepresentative segment := by
  apply (hC.sameMaximalOvSegment_iff_eq _ _).mp
  exact M.sameMaximalOvSegment_of_mem_maximalOvSegment segment
    (by
      have : (M.orientedCSkeletonEdge hpath segment).lastEdge ∈
          (M.orientedCSkeletonEdge hpath segment).edges.toFinset := by
        simpa using (M.orientedCSkeletonEdge hpath segment).lastEdge_mem
      simpa [M.orientedCSkeletonEdge_toFinset hpath segment] using this)
    (hC.cSkeletonEdgeRepresentative_mem segment)

/-- A C-skeleton edge of a C-molecule is a post-deletion bond exactly when
its unique raw representative is a bond. -/
theorem IsCMolecule.cSkeletonEdgeForm_eq_bond_iff
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    M.cSkeletonEdgeForm hpath segment = .bond ↔
      M.edgeForm (hC.cSkeletonEdgeRepresentative segment) = .bond := by
  rw [M.cSkeletonEdgeForm_eq_bond_iff]
  let edge := hC.cSkeletonEdgeRepresentative segment
  have hfirst := hC.orientedCSkeletonEdge_firstEdge hpath segment
  have hlast := hC.orientedCSkeletonEdge_lastEdge hpath segment
  change
    (M.cAtomsAtEdgeSide
        (M.orientedCSkeletonEdge hpath segment).firstEdge .top).card +
      (M.cAtomsAtEdgeSide
        (M.orientedCSkeletonEdge hpath segment).lastEdge .bottom).card = 2 ↔
      M.edgeForm edge = .bond
  rw [hfirst, hlast,
    hC.card_cAtomsAtEdgeSide_eq_portsOfEdgeOnSide hpath edge .top,
    hC.card_cAtomsAtEdgeSide_eq_portsOfEdgeOnSide hpath edge .bottom]
  constructor
  · intro hslots
    cases hform : M.edgeForm edge with
    | bond => rfl
    | nonemptyEnd status =>
        have hcard := hpath.nonemptyEndArity edge status hform
        rw [← M.portsOfEdgeOnSide_union edge,
          Finset.card_union_of_disjoint
            (M.disjoint_portsOfEdgeOnSide_bottom_top edge)] at hcard
        omega
    | emptyEnd =>
        have hempty := M.portsOfEdge_eq_empty_of_emptyEnd
          hpath.emptyEndArity hform
        rw [← M.portsOfEdgeOnSide_union edge] at hempty
        have hcard :
            (M.portsOfEdgeOnSide edge .bottom).card +
              (M.portsOfEdgeOnSide edge .top).card = 0 := by
          rw [← Finset.card_union_of_disjoint
            (M.disjoint_portsOfEdgeOnSide_bottom_top edge), hempty]
          rfl
        omega
  · intro hbond
    rw [hpath.bondOrientation.topPort_card edge hbond,
      hpath.bondOrientation.bottomPort_card edge hbond]

/-- Raw bond identities are exactly C-skeleton bond identities in a
C-molecule. -/
def IsCMolecule.cSkeletonBondEquivBondEdge
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) :
    M.CSkeletonBond hpath ≃ M.BondEdge where
  toFun bond := ⟨hC.cSkeletonEdgeRepresentative bond.1,
    (hC.cSkeletonEdgeForm_eq_bond_iff hpath bond.1).mp bond.2⟩
  invFun bond := ⟨M.maximalOvSegmentOf bond.1, by
    apply (hC.cSkeletonEdgeForm_eq_bond_iff hpath _).mpr
    change M.edgeForm
      (hC.cSkeletonEdgeEquivEdge
        (hC.cSkeletonEdgeEquivEdge.symm bond.1)) = .bond
    rw [hC.cSkeletonEdgeEquivEdge.apply_symm_apply]
    exact bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact hC.cSkeletonEdgeEquivEdge.symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact hC.cSkeletonEdgeEquivEdge.apply_symm_apply bond.1

end

end RawIncidence

end Boltzmann.Molecule
