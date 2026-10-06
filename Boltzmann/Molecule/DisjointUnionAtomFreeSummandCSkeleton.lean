module

public import Boltzmann.Molecule.DisjointUnionAtomFreeSummand

/-!
# C-skeleton orientation under the atom-free coproduct

This file transports the ordered maximal-ov-segment presentation used by the
deleted C-skeleton across the coproduct with one atom-free line.  Source edges
enter through the exact left finite-carrier embedding.  Mapping an oriented
segment edge by edge preserves its first edge, last edge, edge finset, and
maximality.  The canonical orientation chosen for the corresponding
extensional C-skeleton edge is then proved literally equal to that mapped
ordered segment.

The orientation equality preserves and reflects both retained C-endpoint
slots.  Hence it preserves the endpoint-slot number and the post-deletion
edge form.  Source C-skeleton bonds map injectively, and every target bond
comes from a source bond: the additional singleton segment on the atom-free
line has no retained C-endpoint slot and cannot have bond form.  These maps
assemble into an explicit equivalence of the literal bond carriers.

This is a structural representation bridge.  It does not yet restrict bonds
to one layer, construct a layer C-skeleton multigraph or cluster equivalence,
transport any cluster count or forest predicate, construct
`AtomFreeSummandPreservesClusterData`, or remove a premise from the
Definition-3.20 representative results.

Paper map: Definition 3.1(2) and (4), printed page 26, supplies the directed
particle-line paths and maximal ov-segments; Definition 3.10, printed pages
28--29, deletes O-atoms without breaking particle lines or ov-segments; and
Definition 3.11, printed page 29, defines clusters from the connected
components after that deletion.  The library's ordered ov-segment and
C-skeleton edge and bond carriers are an explicit derived implementation of
those paper definitions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open RawIncidence

variable (M : MoleculeData)

/-- Exact left naming map from source edges into the atom-free coproduct. -/
abbrev sourceEdgeMap_withAtomFreeLine :
    M.incidence.Edge → M.withAtomFreeLine.incidence.Edge :=
  inlEdge M.incidence (emptyLineData M.layers.bounds).incidence

/-- The exact source-edge naming map is injective. -/
theorem sourceEdgeMap_withAtomFreeLine_injective :
    Function.Injective (sourceEdgeMap_withAtomFreeLine M) :=
  (inlEdge M.incidence
    (emptyLineData M.layers.bounds).incidence).injective

/-- Map an ordered source ov-segment edge for edge into the atom-free
coproduct. -/
def ovSegmentMap_withAtomFreeLine
    (segment : M.incidence.OvSegment) :
    M.withAtomFreeLine.incidence.OvSegment where
  edges := segment.edges.map (sourceEdgeMap_withAtomFreeLine M)
  nonempty := by simpa using segment.nonempty
  nodup := segment.nodup.map
    (sourceEdgeMap_withAtomFreeLine_injective M)
  chain := by
    rw [List.isChain_map]
    exact segment.chain.imp fun {first second} hnext ↦ by
      change M.withAtomFreeLine.incidence.OSerialNext
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence first)
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence second)
      exact oSerialNext_inl M first second hnext

@[simp]
theorem ovSegmentMap_withAtomFreeLine_firstEdge
    (segment : M.incidence.OvSegment) :
    (ovSegmentMap_withAtomFreeLine M segment).firstEdge =
      sourceEdgeMap_withAtomFreeLine M segment.firstEdge := by
  unfold RawIncidence.OvSegment.firstEdge ovSegmentMap_withAtomFreeLine
  exact List.head_map _

@[simp]
theorem ovSegmentMap_withAtomFreeLine_lastEdge
    (segment : M.incidence.OvSegment) :
    (ovSegmentMap_withAtomFreeLine M segment).lastEdge =
      sourceEdgeMap_withAtomFreeLine M segment.lastEdge := by
  unfold RawIncidence.OvSegment.lastEdge ovSegmentMap_withAtomFreeLine
  exact List.getLast_map _

theorem ovSegmentMap_withAtomFreeLine_toFinset
    (segment : M.incidence.OvSegment) :
    (ovSegmentMap_withAtomFreeLine M segment).edges.toFinset =
      segment.edges.toFinset.image
        (sourceEdgeMap_withAtomFreeLine M) := by
  classical
  ext edge
  simp [ovSegmentMap_withAtomFreeLine]

/-- Maximal ordered source segments remain maximal after the atom-free
coproduct. -/
theorem ovSegmentMap_withAtomFreeLine_isMaximal
    (h : M.WellFormed) (segment : M.incidence.OvSegment)
    (hmax : segment.IsMaximal) :
    (ovSegmentMap_withAtomFreeLine M segment).IsMaximal := by
  apply
    RawIncidence.OvSegment.isMaximal_of_edges_toFinset_eq_maximalOvSegmentEdges
  calc
    (ovSegmentMap_withAtomFreeLine M segment).edges.toFinset =
        segment.edges.toFinset.image
          (sourceEdgeMap_withAtomFreeLine M) :=
      ovSegmentMap_withAtomFreeLine_toFinset M segment
    _ = (M.incidence.maximalOvSegmentEdges segment.firstEdge).image
        (sourceEdgeMap_withAtomFreeLine M) :=
      congrArg (Finset.image (sourceEdgeMap_withAtomFreeLine M))
        ((RawIncidence.OvSegment.LinePathWellFormed.isMaximal_ovSegment_iff
          h.linePathWellFormed segment).mp hmax)
    _ = M.withAtomFreeLine.incidence.maximalOvSegmentEdges
        (sourceEdgeMap_withAtomFreeLine M segment.firstEdge) :=
      (maximalOvSegmentEdges_inl M segment.firstEdge).symm
    _ = M.withAtomFreeLine.incidence.maximalOvSegmentEdges
        (ovSegmentMap_withAtomFreeLine M segment).firstEdge := by
      rw [ovSegmentMap_withAtomFreeLine_firstEdge]

/-- Map an extensional source C-skeleton edge to its exact left-named edge
class in the atom-free coproduct. -/
noncomputable def cSkeletonEdgeMap_withAtomFreeLine
    (segment : M.incidence.CSkeletonEdge) :
    M.withAtomFreeLine.incidence.CSkeletonEdge :=
  ⟨segment.1.image (sourceEdgeMap_withAtomFreeLine M), by
    rw [M.withAtomFreeLine.incidence.mem_maximalOvSegments]
    rcases (M.incidence.mem_maximalOvSegments segment.1).mp segment.2 with
      ⟨edge, hedge⟩
    refine ⟨sourceEdgeMap_withAtomFreeLine M edge, ?_⟩
    rw [maximalOvSegmentEdges_inl M edge, hedge]
    rfl⟩

@[simp]
theorem cSkeletonEdgeMap_withAtomFreeLine_val
    (segment : M.incidence.CSkeletonEdge) :
    (cSkeletonEdgeMap_withAtomFreeLine M segment).1 =
      segment.1.image (sourceEdgeMap_withAtomFreeLine M) :=
  rfl

/-- The canonical source-facing orientation of a named C-skeleton edge is
literally the edgewise map of its canonical source orientation. -/
theorem orientedCSkeletonEdge_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) :
    M.withAtomFreeLine.incidence.orientedCSkeletonEdge
        hunion.linePathWellFormed
        (cSkeletonEdgeMap_withAtomFreeLine M segment) =
      ovSegmentMap_withAtomFreeLine M
        (M.incidence.orientedCSkeletonEdge h.linePathWellFormed segment) := by
  apply
    RawIncidence.OvSegment.LinePathWellFormed.ovSegment_eq_of_edges_toFinset_eq
      hunion.linePathWellFormed
  calc
    (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
        hunion.linePathWellFormed
        (cSkeletonEdgeMap_withAtomFreeLine M segment)).edges.toFinset =
        (cSkeletonEdgeMap_withAtomFreeLine M segment).1 :=
      M.withAtomFreeLine.incidence.orientedCSkeletonEdge_toFinset
        hunion.linePathWellFormed _
    _ = segment.1.image (sourceEdgeMap_withAtomFreeLine M) := rfl
    _ = (M.incidence.orientedCSkeletonEdge h.linePathWellFormed
        segment).edges.toFinset.image
          (sourceEdgeMap_withAtomFreeLine M) := by
      rw [M.incidence.orientedCSkeletonEdge_toFinset h.linePathWellFormed]
    _ = (ovSegmentMap_withAtomFreeLine M
        (M.incidence.orientedCSkeletonEdge h.linePathWellFormed
          segment)).edges.toFinset :=
      (ovSegmentMap_withAtomFreeLine_toFinset M _).symm

/-- Raw source endpoint incidence is preserved and reflected exactly. -/
theorem edgeAtAtomOnSide_withAtomFreeLine_iff
    (atom : M.incidence.Atom) (side : Side) (edge : M.incidence.Edge) :
    M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
        (atomEquiv M atom) side
        (sourceEdgeMap_withAtomFreeLine M edge) ↔
      M.incidence.EdgeAtAtomOnSide atom side edge := by
  constructor
  · intro htarget
    obtain ⟨source, hname, hsource⟩ :=
      edgeAtAtomOnSide_withAtomFreeLine_cases M atom side
        (sourceEdgeMap_withAtomFreeLine M edge) (by simpa using htarget)
    have hedge : edge = source :=
      sourceEdgeMap_withAtomFreeLine_injective M hname
    rwa [hedge]
  · intro hsource
    exact disjointUnion_edgeAtAtomOnSide_inl M.incidence
      (emptyLineData M.layers.bounds).incidence hsource

/-- Retained C-atom endpoint incidence is preserved and reflected exactly. -/
theorem edgeAtAtomOnSide_cAtom_withAtomFreeLine_iff
    (atom : M.incidence.CAtom) (side : Side) (edge : M.incidence.Edge) :
    M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
        (cAtomEquiv M atom).1 side
        (sourceEdgeMap_withAtomFreeLine M edge) ↔
      M.incidence.EdgeAtAtomOnSide atom.1 side edge := by
  simpa using edgeAtAtomOnSide_withAtomFreeLine_iff M atom.1 side edge

/-- Exact lower boundary-slot membership under a named C-skeleton edge. -/
theorem mem_lowerBoundary_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) (atom : M.incidence.CAtom) :
    cAtomEquiv M atom ∈ M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
          hunion.linePathWellFormed
          (cSkeletonEdgeMap_withAtomFreeLine M segment)).firstEdge .top ↔
      atom ∈ M.incidence.cAtomsAtEdgeSide
        (M.incidence.orientedCSkeletonEdge
          h.linePathWellFormed segment).firstEdge .top := by
  rw [orientedCSkeletonEdge_withAtomFreeLine M h hunion,
    ovSegmentMap_withAtomFreeLine_firstEdge,
    M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide,
    M.incidence.mem_cAtomsAtEdgeSide]
  exact edgeAtAtomOnSide_cAtom_withAtomFreeLine_iff M atom .top _

/-- Exact upper boundary-slot membership under a named C-skeleton edge. -/
theorem mem_upperBoundary_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) (atom : M.incidence.CAtom) :
    cAtomEquiv M atom ∈ M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
          hunion.linePathWellFormed
          (cSkeletonEdgeMap_withAtomFreeLine M segment)).lastEdge .bottom ↔
      atom ∈ M.incidence.cAtomsAtEdgeSide
        (M.incidence.orientedCSkeletonEdge
          h.linePathWellFormed segment).lastEdge .bottom := by
  rw [orientedCSkeletonEdge_withAtomFreeLine M h hunion,
    ovSegmentMap_withAtomFreeLine_lastEdge,
    M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide,
    M.incidence.mem_cAtomsAtEdgeSide]
  exact edgeAtAtomOnSide_cAtom_withAtomFreeLine_iff M atom .bottom _

/-- The two endpoint-slot counts of a named C-skeleton edge are unchanged. -/
theorem cSkeletonEndpointSlotNumber_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) :
    M.withAtomFreeLine.incidence.cSkeletonEndpointSlotNumber
        hunion.linePathWellFormed
        (cSkeletonEdgeMap_withAtomFreeLine M segment) =
      M.incidence.cSkeletonEndpointSlotNumber h.linePathWellFormed segment := by
  change
    (M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
          hunion.linePathWellFormed
          (cSkeletonEdgeMap_withAtomFreeLine M segment)).firstEdge .top).card +
      (M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
          hunion.linePathWellFormed
          (cSkeletonEdgeMap_withAtomFreeLine M segment)).lastEdge
          .bottom).card =
    (M.incidence.cAtomsAtEdgeSide
        (M.incidence.orientedCSkeletonEdge
          h.linePathWellFormed segment).firstEdge .top).card +
      (M.incidence.cAtomsAtEdgeSide
        (M.incidence.orientedCSkeletonEdge
          h.linePathWellFormed segment).lastEdge .bottom).card
  congr 1
  · let sourceSlot := {atom : M.incidence.CAtom // atom ∈
        M.incidence.cAtomsAtEdgeSide
          (M.incidence.orientedCSkeletonEdge
            h.linePathWellFormed segment).firstEdge .top}
    let targetSlot := {atom : M.withAtomFreeLine.incidence.CAtom // atom ∈
        M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
          (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
            hunion.linePathWellFormed
            (cSkeletonEdgeMap_withAtomFreeLine M segment)).firstEdge .top}
    let slotEquiv : sourceSlot ≃ targetSlot :=
      Equiv.subtypeEquiv (cAtomEquiv M) fun atom ↦
        (mem_lowerBoundary_withAtomFreeLine_iff
          M h hunion segment atom).symm
    calc
      _ = Fintype.card targetSlot := (Fintype.card_coe _).symm
      _ = Fintype.card sourceSlot := Fintype.card_congr slotEquiv.symm
      _ = _ := Fintype.card_coe _
  · let sourceSlot := {atom : M.incidence.CAtom // atom ∈
        M.incidence.cAtomsAtEdgeSide
          (M.incidence.orientedCSkeletonEdge
            h.linePathWellFormed segment).lastEdge .bottom}
    let targetSlot := {atom : M.withAtomFreeLine.incidence.CAtom // atom ∈
        M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
          (M.withAtomFreeLine.incidence.orientedCSkeletonEdge
            hunion.linePathWellFormed
            (cSkeletonEdgeMap_withAtomFreeLine M segment)).lastEdge .bottom}
    let slotEquiv : sourceSlot ≃ targetSlot :=
      Equiv.subtypeEquiv (cAtomEquiv M) fun atom ↦
        (mem_upperBoundary_withAtomFreeLine_iff
          M h hunion segment atom).symm
    calc
      _ = Fintype.card targetSlot := (Fintype.card_coe _).symm
      _ = Fintype.card sourceSlot := Fintype.card_congr slotEquiv.symm
      _ = _ := Fintype.card_coe _

/-- Named source C-skeleton edges preserve their post-deletion edge form. -/
theorem cSkeletonEdgeForm_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) :
    M.withAtomFreeLine.incidence.cSkeletonEdgeForm hunion.linePathWellFormed
        (cSkeletonEdgeMap_withAtomFreeLine M segment) =
      M.incidence.cSkeletonEdgeForm h.linePathWellFormed segment := by
  unfold RawIncidence.cSkeletonEdgeForm
  rw [cSkeletonEndpointSlotNumber_withAtomFreeLine M h hunion segment]

private noncomputable def cSkeletonBondMap_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed) :
    M.incidence.CSkeletonBond h.linePathWellFormed →
      M.withAtomFreeLine.incidence.CSkeletonBond hunion.linePathWellFormed :=
  fun bond ↦ ⟨cSkeletonEdgeMap_withAtomFreeLine M bond.1, by
    rw [cSkeletonEdgeForm_withAtomFreeLine M h hunion]
    exact bond.2⟩

private theorem cSkeletonEdgeMap_withAtomFreeLine_injective :
    Function.Injective (cSkeletonEdgeMap_withAtomFreeLine M) := by
  intro first second heq
  apply Subtype.ext
  apply Finset.image_injective
    (sourceEdgeMap_withAtomFreeLine_injective M)
  exact congrArg Subtype.val heq

private theorem cSkeletonBondMap_withAtomFreeLine_injective
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed) :
    Function.Injective (cSkeletonBondMap_withAtomFreeLine M h hunion) := by
  intro first second heq
  apply Subtype.ext
  apply cSkeletonEdgeMap_withAtomFreeLine_injective M
  have hsegments := congrArg Subtype.val heq
  change cSkeletonEdgeMap_withAtomFreeLine M first.1 =
    cSkeletonEdgeMap_withAtomFreeLine M second.1 at hsegments
  exact hsegments

/-- A target C-skeleton bond cannot be the atom-free singleton segment: its
occupied lower C-endpoint forces its canonical first edge to be source
named. -/
private theorem cSkeletonBondMap_withAtomFreeLine_surjective
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed) :
    Function.Surjective (cSkeletonBondMap_withAtomFreeLine M h hunion) := by
  intro targetBond
  let targetSegment := targetBond.1
  let targetOriented := M.withAtomFreeLine.incidence.orientedCSkeletonEdge
    hunion.linePathWellFormed targetSegment
  have hslots : M.withAtomFreeLine.incidence.cSkeletonEndpointSlotNumber
      hunion.linePathWellFormed targetSegment = 2 :=
    (M.withAtomFreeLine.incidence.cSkeletonEdgeForm_eq_bond_iff
      hunion.linePathWellFormed targetSegment).mp targetBond.2
  have hlowerLe := M.withAtomFreeLine.incidence.card_cAtomsAtEdgeSide_le_one
    hunion.linePathWellFormed targetOriented.firstEdge .top
  have hupperLe := M.withAtomFreeLine.incidence.card_cAtomsAtEdgeSide_le_one
    hunion.linePathWellFormed targetOriented.lastEdge .bottom
  have hsum :
      (M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        targetOriented.firstEdge .top).card +
      (M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        targetOriented.lastEdge .bottom).card = 2 :=
    hslots
  have hlowerCard :
      (M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        targetOriented.firstEdge .top).card = 1 := by
    omega
  let targetAtom : M.withAtomFreeLine.incidence.CAtom :=
    Classical.choose (Finset.card_pos.mp (by rw [hlowerCard]; omega))
  have htargetAtomMem : targetAtom ∈
      M.withAtomFreeLine.incidence.cAtomsAtEdgeSide
        targetOriented.firstEdge .top :=
    Classical.choose_spec (Finset.card_pos.mp (by rw [hlowerCard]; omega))
  let sourceAtom := (cAtomEquiv M).symm targetAtom
  have htargetIncidence : M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
      (cAtomEquiv M sourceAtom).1 .top targetOriented.firstEdge := by
    have hincidence :=
      (M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        htargetAtomMem
    have hatom : cAtomEquiv M sourceAtom = targetAtom :=
      (cAtomEquiv M).apply_symm_apply targetAtom
    simpa [targetAtom, targetOriented, hatom] using hincidence
  obtain ⟨sourceEdge, hfirstName, _⟩ :=
    edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom.1 .top
      targetOriented.firstEdge (by simpa using htargetIncidence)
  let sourceSegment := M.incidence.maximalOvSegmentOf sourceEdge
  have htargetFirst : targetOriented.firstEdge ∈ targetSegment.1 := by
    have hmem : targetOriented.firstEdge ∈ targetOriented.edges.toFinset := by
      simpa using targetOriented.firstEdge_mem
    simpa [targetOriented, targetSegment,
      M.withAtomFreeLine.incidence.orientedCSkeletonEdge_toFinset
        hunion.linePathWellFormed targetSegment] using hmem
  have htargetOwner : targetSegment =
      M.withAtomFreeLine.incidence.maximalOvSegmentOf
        targetOriented.firstEdge :=
    (M.withAtomFreeLine.incidence.existsUnique_maximalOvSegment
      targetOriented.firstEdge).unique htargetFirst
        (M.withAtomFreeLine.incidence.mem_maximalOvSegmentOf
          targetOriented.firstEdge)
  have hsegment : targetSegment =
      cSkeletonEdgeMap_withAtomFreeLine M sourceSegment := by
    apply Subtype.ext
    calc
      targetSegment.1 =
          M.withAtomFreeLine.incidence.maximalOvSegmentEdges
            targetOriented.firstEdge :=
        congrArg Subtype.val htargetOwner
      _ = M.withAtomFreeLine.incidence.maximalOvSegmentEdges
          (sourceEdgeMap_withAtomFreeLine M sourceEdge) := by
        rw [hfirstName]
      _ = (M.incidence.maximalOvSegmentEdges sourceEdge).image
          (sourceEdgeMap_withAtomFreeLine M) :=
        maximalOvSegmentEdges_inl M sourceEdge
      _ = (cSkeletonEdgeMap_withAtomFreeLine M sourceSegment).1 := rfl
  have htargetForm : M.withAtomFreeLine.incidence.cSkeletonEdgeForm
      hunion.linePathWellFormed
      (cSkeletonEdgeMap_withAtomFreeLine M sourceSegment) = .bond := by
    rw [← hsegment]
    exact targetBond.2
  have hsourceForm : M.incidence.cSkeletonEdgeForm h.linePathWellFormed
      sourceSegment = .bond :=
    (cSkeletonEdgeForm_withAtomFreeLine M h hunion sourceSegment).symm.trans
      htargetForm
  let sourceBond : M.incidence.CSkeletonBond h.linePathWellFormed :=
    ⟨sourceSegment, hsourceForm⟩
  refine ⟨sourceBond, ?_⟩
  apply Subtype.ext
  exact hsegment.symm

/-- Exact equivalence of literal C-skeleton bonds.  The additional atom-free
segment has no endpoint slots and is absent from the target bond carrier. -/
noncomputable def cSkeletonBondEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed) :
    M.incidence.CSkeletonBond h.linePathWellFormed ≃
      M.withAtomFreeLine.incidence.CSkeletonBond hunion.linePathWellFormed :=
  Equiv.ofBijective (cSkeletonBondMap_withAtomFreeLine M h hunion)
    ⟨cSkeletonBondMap_withAtomFreeLine_injective M h hunion,
      cSkeletonBondMap_withAtomFreeLine_surjective M h hunion⟩

@[simp]
theorem cSkeletonBondEquiv_withAtomFreeLine_val
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (bond : M.incidence.CSkeletonBond h.linePathWellFormed) :
    (cSkeletonBondEquiv_withAtomFreeLine M h hunion bond).1 =
      cSkeletonEdgeMap_withAtomFreeLine M bond.1 :=
  rfl

end Boltzmann.Molecule.MoleculeData
