module

public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.OCreationDeletedClusterGraph
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Normal-form boundaries for iterated O-deletion

Paper Proposition 5.10 uses that a molecule obtained by inserting O-atoms
remembers the C-molecule from which it was created.  At the level of the
certified surgery relation, this is an all-O-deletion normal-form statement.

This file separates two facts that must not be conflated.

* Unconditionally, every complete deletion sequence transports the exact
  C-atom carrier and the exact C-skeleton-edge carrier.  It also preserves
  side-resolved incidence and the three-valued post-deletion edge form.
  Hence two terminal C-molecules reached from the same source have canonically
  equivalent C-skeleton presentations, independently of deletion order.
* A complete `MoleculeDataIso` additionally has to reconstruct raw ports,
  particle-line ownership, layer data, end status, and initial links.  The
  existing one-step library does not yet provide a local diamond theorem for
  those data.  `ODeletionTerminalDiamondCriterion` records precisely the
  missing local confluence input, and the theorem at the end proves that this
  input implies uniqueness of every terminal all-O-deleted molecule.

No inhabitant of the diamond criterion is asserted here.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace AllODeletion

/-! ## Order-independent C-skeleton carrier transport -/

/-- Exact transport of retained C-atoms through a complete O-deletion
sequence. -/
def cAtomEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.CAtom ≃ target.incidence.CAtom := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.CAtom
  | step first _ ih => exact first.cAtomEquiv.trans ih

/-- Exact transport of maximal O-serial edge classes through a complete
O-deletion sequence. -/
def cSkeletonEdgeEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.CSkeletonEdge ≃ target.incidence.CSkeletonEdge := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.CSkeletonEdge
  | step first _ ih => exact first.cSkeletonEdgeEquiv.trans ih

@[simp]
theorem cAtomEquiv_done (data : MoleculeData) (wellFormed : data.WellFormed)
    (isCMolecule : data.IsCMolecule) :
    (AllODeletion.done data wellFormed isCMolecule).cAtomEquiv =
      Equiv.refl data.incidence.CAtom :=
  rfl

@[simp]
theorem cSkeletonEdgeEquiv_done (data : MoleculeData)
    (wellFormed : data.WellFormed) (isCMolecule : data.IsCMolecule) :
    (AllODeletion.done data wellFormed isCMolecule).cSkeletonEdgeEquiv =
      Equiv.refl data.incidence.CSkeletonEdge :=
  rfl

@[simp]
theorem cAtomEquiv_step {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : AllODeletion middle target) :
    (AllODeletion.step first rest).cAtomEquiv =
      first.cAtomEquiv.trans rest.cAtomEquiv :=
  rfl

@[simp]
theorem cSkeletonEdgeEquiv_step {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : AllODeletion middle target) :
    (AllODeletion.step first rest).cSkeletonEdgeEquiv =
      first.cSkeletonEdgeEquiv.trans rest.cSkeletonEdgeEquiv :=
  rfl

/-- Side-resolved incidence of a retained C-atom with a post-deletion edge
is invariant along an arbitrary complete deletion sequence. -/
theorem cSkeletonEdgeIncidentAtOnSide_map_iff
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) (side : Side) :
    target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv segment)
        (deletion.cAtomEquiv atom).1 side ↔
      source.incidence.CSkeletonEdgeIncidentAtOnSide
        segment atom.1 side := by
  induction deletion with
  | done data _ _ => rfl
  | step first rest ih =>
      simpa only [cSkeletonEdgeEquiv_step, cAtomEquiv_step,
        Equiv.trans_apply] using
        (Iff.trans
          (ih (first.cSkeletonEdgeEquiv segment)
            (first.cAtomEquiv atom))
          (first.cSkeletonEdgeIncidentAtOnSide_map_iff segment atom side))

/-- Unoriented retained C-atom incidence is invariant along an arbitrary
complete deletion sequence. -/
theorem cSkeletonEdgeIncidentAt_map_iff
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) :
    target.incidence.CSkeletonEdgeIncidentAt
        (deletion.cSkeletonEdgeEquiv segment)
        (deletion.cAtomEquiv atom).1 ↔
      source.incidence.CSkeletonEdgeIncidentAt segment atom.1 := by
  constructor
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
        segment atom side).mp hside⟩
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
        segment atom side).mpr hside⟩

/-- The three-valued edge form of the all-O-deleted C-skeleton is invariant
along an arbitrary complete deletion sequence.  This is stronger than mere
preservation of the number of skeleton edges: it distinguishes bonds,
nonempty ends, and empty ends. -/
theorem cSkeletonEdgeForm_map
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    target.incidence.cSkeletonEdgeForm
        deletion.target_wellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) =
      source.incidence.cSkeletonEdgeForm
        deletion.source_wellFormed.linePathWellFormed segment := by
  induction deletion with
  | done data _ _ => rfl
  | step first rest ih =>
      simpa only [cSkeletonEdgeEquiv_step, Equiv.trans_apply] using
        (Eq.trans
          (ih (first.cSkeletonEdgeEquiv segment))
          (first.cSkeletonEdgeForm_map segment))

/-! ## Comparison of two terminal presentations -/

/-- Canonical comparison of the retained C-atoms in two complete deletion
results of one literal source. -/
def terminalCAtomEquiv {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    firstTarget.incidence.CAtom ≃ secondTarget.incidence.CAtom :=
  first.cAtomEquiv.symm.trans second.cAtomEquiv

/-- Canonical comparison of the C-skeleton edges in two complete deletion
results of one literal source. -/
def terminalCSkeletonEdgeEquiv
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    firstTarget.incidence.CSkeletonEdge ≃
      secondTarget.incidence.CSkeletonEdge :=
  first.cSkeletonEdgeEquiv.symm.trans second.cSkeletonEdgeEquiv

/-- The canonical terminal comparison preserves every side-resolved
C-skeleton incidence. -/
theorem terminalCSkeletonEdgeIncidentAtOnSide_iff
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget)
    (segment : firstTarget.incidence.CSkeletonEdge)
    (atom : firstTarget.incidence.CAtom) (side : Side) :
    secondTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        (terminalCSkeletonEdgeEquiv first second segment)
        (terminalCAtomEquiv first second atom).1 side ↔
      firstTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        segment atom.1 side := by
  let sourceSegment := first.cSkeletonEdgeEquiv.symm segment
  let sourceAtom := first.cAtomEquiv.symm atom
  have hsegment : first.cSkeletonEdgeEquiv sourceSegment = segment :=
    first.cSkeletonEdgeEquiv.apply_symm_apply segment
  have hatom : first.cAtomEquiv sourceAtom = atom :=
    first.cAtomEquiv.apply_symm_apply atom
  change
    secondTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        (second.cSkeletonEdgeEquiv sourceSegment)
        (second.cAtomEquiv sourceAtom).1 side ↔
      firstTarget.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 side
  rw [second.cSkeletonEdgeIncidentAtOnSide_map_iff sourceSegment sourceAtom side]
  simpa [hsegment, hatom] using
    (first.cSkeletonEdgeIncidentAtOnSide_map_iff
      sourceSegment sourceAtom side).symm

/-- The canonical terminal comparison preserves the exact three-valued
post-deletion edge form. -/
theorem terminalCSkeletonEdgeForm_map
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget)
    (segment : firstTarget.incidence.CSkeletonEdge) :
    secondTarget.incidence.cSkeletonEdgeForm
        second.target_wellFormed.linePathWellFormed
        (terminalCSkeletonEdgeEquiv first second segment) =
      firstTarget.incidence.cSkeletonEdgeForm
        first.target_wellFormed.linePathWellFormed segment := by
  let sourceSegment := first.cSkeletonEdgeEquiv.symm segment
  have hsegment : first.cSkeletonEdgeEquiv sourceSegment = segment :=
    first.cSkeletonEdgeEquiv.apply_symm_apply segment
  change
    secondTarget.incidence.cSkeletonEdgeForm
        second.target_wellFormed.linePathWellFormed
        (second.cSkeletonEdgeEquiv sourceSegment) =
      firstTarget.incidence.cSkeletonEdgeForm
        first.target_wellFormed.linePathWellFormed segment
  rw [second.cSkeletonEdgeForm_map sourceSegment]
  simpa [hsegment] using (first.cSkeletonEdgeForm_map sourceSegment).symm

/-! ## The raw atom-edge shadow of a terminal C-molecule -/

/-- In a C-molecule the bundled C-atom subtype is equivalent to the complete
raw atom carrier. -/
def _root_.Boltzmann.Molecule.RawIncidence.IsCMolecule.cAtomEquivAtom
    {M : RawIncidence} (hC : M.IsCMolecule) : M.CAtom ≃ M.Atom where
  toFun atom := atom.1
  invFun atom := ⟨atom, hC atom⟩
  left_inv atom := by exact Subtype.ext rfl
  right_inv _ := rfl

/-- In a C-molecule, incidence of a singleton maximal segment is exactly
incidence of its raw edge representative. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.IsCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
    {M : RawIncidence} (hC : M.IsCMolecule)
    (edge : M.Edge) (atom : M.Atom) (side : Side) :
    M.CSkeletonEdgeIncidentAtOnSide (M.maximalOvSegmentOf edge) atom side ↔
      M.EdgeAtAtomOnSide atom side edge := by
  constructor
  · rintro ⟨other, hother, hincidence⟩
    have hsame : M.SameMaximalOvSegment edge other := by
      exact (M.mem_maximalOvSegmentEdges edge other).mp hother
    have hedge : edge = other :=
      (hC.sameMaximalOvSegment_iff_eq edge other).mp hsame
    simpa [hedge] using hincidence
  · intro hincidence
    exact ⟨edge, M.mem_maximalOvSegmentOf edge, hincidence⟩

/-- For a C-molecule, the number of C-skeleton endpoint slots of the
singleton segment represented by an edge is exactly the number of raw ports
of that edge. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.IsCMolecule.cSkeletonEndpointSlotNumber_maximalOvSegmentOf
    {M : RawIncidence} (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    M.cSkeletonEndpointSlotNumber hpath (M.maximalOvSegmentOf edge) =
      (M.portsOfEdge edge).card := by
  change
    (M.cAtomsAtEdgeSide
        (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf edge)).firstEdge .top).card +
      (M.cAtomsAtEdgeSide
        (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf edge)).lastEdge .bottom).card =
      (M.portsOfEdge edge).card
  rw [hC.orientedCSkeletonEdge_firstEdge hpath,
    hC.orientedCSkeletonEdge_lastEdge hpath]
  have hrepresentative :
      hC.cSkeletonEdgeRepresentative (M.maximalOvSegmentOf edge) = edge :=
    hC.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  rw [hrepresentative,
    hC.card_cAtomsAtEdgeSide_eq_portsOfEdgeOnSide hpath edge .top,
    hC.card_cAtomsAtEdgeSide_eq_portsOfEdgeOnSide hpath edge .bottom,
    Nat.add_comm,
    ← Finset.card_union_of_disjoint
      (M.disjoint_portsOfEdgeOnSide_bottom_top edge),
    M.portsOfEdgeOnSide_union edge]

/-- On certified full incidence data, the exact raw edge form is determined
by the cardinality of its port fiber. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.LinePathWellFormed.edgeForm_eq_of_ports_card_eq_of_full
    {first second : RawIncidence}
    (firstPath : first.LinePathWellFormed)
    (secondPath : second.LinePathWellFormed)
    (firstFull : first.IsFull) (secondFull : second.IsFull)
    (firstEdge : first.Edge) (secondEdge : second.Edge)
    (hcard : (second.portsOfEdge secondEdge).card =
      (first.portsOfEdge firstEdge).card) :
    second.edgeForm secondEdge = first.edgeForm firstEdge := by
  have firstCases :
      (first.edgeForm firstEdge = .bond ∧
          (first.portsOfEdge firstEdge).card = 2) ∨
        (first.edgeForm firstEdge = .nonemptyEnd .free ∧
          (first.portsOfEdge firstEdge).card = 1) ∨
        (first.edgeForm firstEdge = .emptyEnd ∧
          (first.portsOfEdge firstEdge).card = 0) := by
    cases hform : first.edgeForm firstEdge with
    | bond =>
        exact Or.inl ⟨rfl,
          firstPath.bondOrientation.bondsHaveTwoPorts firstEdge hform⟩
    | nonemptyEnd status =>
        cases status with
        | free =>
            exact Or.inr (Or.inl ⟨rfl,
              firstPath.nonemptyEndArity firstEdge .free hform⟩)
        | fixed =>
            exact False.elim
              ((first.isFull_iff_no_fixedEnd.mp firstFull firstEdge) hform)
    | emptyEnd =>
        exact Or.inr (Or.inr ⟨rfl,
          firstPath.emptyEndArity firstEdge hform⟩)
  have secondCases :
      (second.edgeForm secondEdge = .bond ∧
          (second.portsOfEdge secondEdge).card = 2) ∨
        (second.edgeForm secondEdge = .nonemptyEnd .free ∧
          (second.portsOfEdge secondEdge).card = 1) ∨
        (second.edgeForm secondEdge = .emptyEnd ∧
          (second.portsOfEdge secondEdge).card = 0) := by
    cases hform : second.edgeForm secondEdge with
    | bond =>
        exact Or.inl ⟨rfl,
          secondPath.bondOrientation.bondsHaveTwoPorts secondEdge hform⟩
    | nonemptyEnd status =>
        cases status with
        | free =>
            exact Or.inr (Or.inl ⟨rfl,
              secondPath.nonemptyEndArity secondEdge .free hform⟩)
        | fixed =>
            exact False.elim
              ((second.isFull_iff_no_fixedEnd.mp secondFull secondEdge) hform)
    | emptyEnd =>
        exact Or.inr (Or.inr ⟨rfl,
          secondPath.emptyEndArity secondEdge hform⟩)
  rcases firstCases with firstBond | firstFree | firstEmpty <;>
    rcases secondCases with secondBond | secondFree | secondEmpty
  · exact secondBond.1.trans firstBond.1.symm
  · omega
  · omega
  · omega
  · exact secondFree.1.trans firstFree.1.symm
  · omega
  · omega
  · omega
  · exact secondEmpty.1.trans firstEmpty.1.symm

/-- Since every certified C-skeleton has at most two endpoint slots, equality
of its three-valued edge forms is equivalent to equality of the slot counts
needed below. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.cSkeletonEndpointSlotNumber_eq_of_edgeForm_eq
    {first second : RawIncidence}
    (firstPath : first.LinePathWellFormed)
    (secondPath : second.LinePathWellFormed)
    (firstEdge : first.CSkeletonEdge) (secondEdge : second.CSkeletonEdge)
    (hform : second.cSkeletonEdgeForm secondPath secondEdge =
      first.cSkeletonEdgeForm firstPath firstEdge) :
    second.cSkeletonEndpointSlotNumber secondPath secondEdge =
      first.cSkeletonEndpointSlotNumber firstPath firstEdge := by
  cases hfirst : first.cSkeletonEdgeForm firstPath firstEdge with
  | bond =>
      have hsecond := hform.trans hfirst
      exact
        ((second.cSkeletonEdgeForm_eq_bond_iff secondPath secondEdge).mp
          hsecond).trans
        (((first.cSkeletonEdgeForm_eq_bond_iff firstPath firstEdge).mp
          hfirst).symm)
  | nonemptyEnd =>
      have hsecond := hform.trans hfirst
      exact
        ((second.cSkeletonEdgeForm_eq_nonemptyEnd_iff
          secondPath secondEdge).mp hsecond).trans
        (((first.cSkeletonEdgeForm_eq_nonemptyEnd_iff
          firstPath firstEdge).mp hfirst).symm)
  | emptyEnd =>
      have hsecond := hform.trans hfirst
      exact
        ((second.cSkeletonEdgeForm_eq_emptyEnd_iff secondPath secondEdge).mp
          hsecond).trans
        (((first.cSkeletonEdgeForm_eq_emptyEnd_iff firstPath firstEdge).mp
          hfirst).symm)

/-- Canonical comparison of the complete raw atom carriers of two terminal
C-molecules obtained from one source. -/
def terminalAtomEquiv {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    firstTarget.incidence.Atom ≃ secondTarget.incidence.Atom :=
  first.target_isCMolecule.cAtomEquivAtom.symm |>.trans
    (terminalCAtomEquiv first second) |>.trans
      second.target_isCMolecule.cAtomEquivAtom

/-- Canonical comparison of the complete raw edge carriers of two terminal
C-molecules obtained from one source. -/
def terminalEdgeEquiv {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    firstTarget.incidence.Edge ≃ secondTarget.incidence.Edge :=
  first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm |>.trans
    (terminalCSkeletonEdgeEquiv first second) |>.trans
      second.target_isCMolecule.cSkeletonEdgeEquivEdge

/-- The canonical terminal atom-edge comparison preserves side-resolved raw
incidence.  Thus deletion order cannot change the C-skeleton as a graph with
its two local side slots. -/
theorem terminalEdgeAtAtomOnSide_iff
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget)
    (edge : firstTarget.incidence.Edge)
    (atom : firstTarget.incidence.Atom) (side : Side) :
    secondTarget.incidence.EdgeAtAtomOnSide
        (terminalAtomEquiv first second atom) side
        (terminalEdgeEquiv first second edge) ↔
      firstTarget.incidence.EdgeAtAtomOnSide atom side edge := by
  let firstCAtom : firstTarget.incidence.CAtom :=
    first.target_isCMolecule.cAtomEquivAtom.symm atom
  let firstSegment : firstTarget.incidence.CSkeletonEdge :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge
  have hfirstAtom : firstCAtom.1 = atom := rfl
  have hfirstSegment : firstSegment =
      firstTarget.incidence.maximalOvSegmentOf edge := by
    exact first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply edge
  let secondCAtom := terminalCAtomEquiv first second firstCAtom
  let secondSegment := terminalCSkeletonEdgeEquiv first second firstSegment
  have hsecondEdge :
      second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment =
        terminalEdgeEquiv first second edge := by
    rfl
  have hsecondAtom : secondCAtom.1 = terminalAtomEquiv first second atom := by
    rfl
  rw [← hsecondEdge, ← hsecondAtom]
  have hsecondIncidence :=
    RawIncidence.IsCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      second.target_isCMolecule
      (second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment)
      secondCAtom.1 side
  rw [← hsecondIncidence]
  have hsecondSegment :
      secondTarget.incidence.maximalOvSegmentOf
          (second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment) =
        secondSegment := by
    exact second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm_apply_apply
      secondSegment
  rw [hsecondSegment]
  rw [terminalCSkeletonEdgeIncidentAtOnSide_iff first second]
  rw [hfirstSegment, hfirstAtom]
  exact
    RawIncidence.IsCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      first.target_isCMolecule edge atom side

/-- The canonical terminal raw-edge comparison preserves the cardinality of
the complete port fiber.  This is the arity information needed to recover
raw edge forms in full molecules. -/
theorem terminalPortsOfEdgeCard_eq
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget)
    (edge : firstTarget.incidence.Edge) :
    (secondTarget.incidence.portsOfEdge
        (terminalEdgeEquiv first second edge)).card =
      (firstTarget.incidence.portsOfEdge edge).card := by
  let firstSegment := firstTarget.incidence.maximalOvSegmentOf edge
  let secondSegment :=
    secondTarget.incidence.maximalOvSegmentOf
      (terminalEdgeEquiv first second edge)
  have hfirstSegment :
      first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge =
        firstSegment :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply edge
  have hsecondSegment : secondSegment =
      terminalCSkeletonEdgeEquiv first second firstSegment := by
    change
      second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm
          (second.target_isCMolecule.cSkeletonEdgeEquivEdge
            (terminalCSkeletonEdgeEquiv first second
              (first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge))) =
        terminalCSkeletonEdgeEquiv first second firstSegment
    rw [second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm_apply_apply,
      hfirstSegment]
  have hform :
      secondTarget.incidence.cSkeletonEdgeForm
          second.target_wellFormed.linePathWellFormed secondSegment =
        firstTarget.incidence.cSkeletonEdgeForm
          first.target_wellFormed.linePathWellFormed firstSegment := by
    rw [hsecondSegment]
    exact terminalCSkeletonEdgeForm_map first second firstSegment
  have hslots :=
    RawIncidence.cSkeletonEndpointSlotNumber_eq_of_edgeForm_eq
      first.target_wellFormed.linePathWellFormed
      second.target_wellFormed.linePathWellFormed
      firstSegment secondSegment hform
  calc
    (secondTarget.incidence.portsOfEdge
        (terminalEdgeEquiv first second edge)).card =
        secondTarget.incidence.cSkeletonEndpointSlotNumber
          second.target_wellFormed.linePathWellFormed secondSegment :=
      (RawIncidence.IsCMolecule.cSkeletonEndpointSlotNumber_maximalOvSegmentOf
        second.target_isCMolecule
        second.target_wellFormed.linePathWellFormed
        (terminalEdgeEquiv first second edge)).symm
    _ = firstTarget.incidence.cSkeletonEndpointSlotNumber
          first.target_wellFormed.linePathWellFormed firstSegment := hslots
    _ = (firstTarget.incidence.portsOfEdge edge).card :=
      RawIncidence.IsCMolecule.cSkeletonEndpointSlotNumber_maximalOvSegmentOf
        first.target_isCMolecule
        first.target_wellFormed.linePathWellFormed edge

/-- If both terminal results are full, the canonical raw-edge comparison
preserves the exact `EdgeForm`, including the fact that every nonempty end is
free.  The `IsFull` hypotheses here are Definition 3.2's no-fixed-end
condition; they must not be inferred from a carrier whose historical name
uses "full" only for the particle-label set `[N]`. -/
theorem terminalEdgeForm_map_of_full
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget)
    (firstFull : firstTarget.incidence.IsFull)
    (secondFull : secondTarget.incidence.IsFull)
    (edge : firstTarget.incidence.Edge) :
    secondTarget.incidence.edgeForm
        (terminalEdgeEquiv first second edge) =
      firstTarget.incidence.edgeForm edge := by
  exact
    RawIncidence.LinePathWellFormed.edgeForm_eq_of_ports_card_eq_of_full
      first.target_wellFormed.linePathWellFormed
      second.target_wellFormed.linePathWellFormed
      firstFull secondFull edge (terminalEdgeEquiv first second edge)
      (terminalPortsOfEdgeCard_eq first second edge)

end AllODeletion

/-! ## The exact local confluence boundary -/

/-- A local peak of certified O-deletions can be completed to physically
the same terminal molecule, up to a complete molecule-data isomorphism.

The two completing paths are themselves `AllODeletion` witnesses, so their
endpoints are genuine C-molecules.  This is a local condition on pairs of
one-step deletions; it does not assume the desired uniqueness for arbitrary
complete paths. -/
def ODeletionTerminalDiamondCriterion : Prop :=
  ∀ {source left right : MoleculeData},
    ODeletion source left → ODeletion source right →
      ∃ leftNormal rightNormal : MoleculeData,
        Nonempty (AllODeletion left leftNormal) ∧
          Nonempty (AllODeletion right rightNormal) ∧
          Nonempty (MoleculeDataIso leftNormal rightNormal)

/-- A complete normal-form comparison across an exact isomorphism of the two
sources.  The line law fixes the only comparison compatible with transport
of physical particle labels: map a source line to the first terminal and
then across `targetIso`, or first across `sourceIso` and then to the second
terminal.

The structure is deliberately stronger than a bare target isomorphism.  A
bare existential isomorphism need not use the particle-line correspondence
induced by the two deletion sequences. -/
structure AllODeletionIsoNormalFormWitness
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) where
  targetIso : MoleculeDataIso firstTarget secondTarget
  lineEquiv_map : ∀ line : firstSource.incidence.Line,
    targetIso.incidenceIso.lineEquiv (first.lineEquiv line) =
      second.lineEquiv (sourceIso.incidenceIso.lineEquiv line)

/-- The exact global confluence statement still missing from the certified
O-surgery library: all-O deletion is functorial, up to a line-coherent exact
molecule isomorphism, with respect to exact source isomorphisms. -/
def AllODeletionIsoNormalFormCriterion : Prop :=
  ∀ {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget),
    Nonempty (AllODeletionIsoNormalFormWitness sourceIso first second)

/-- A line-coherent all-O normal-form witness transports all-label physical
equivalence from the two source molecules to their terminal C-molecules.
This theorem is the generic labeled bridge required by equation (5.25). -/
theorem physicalLabeledMoleculeEquivalent_of_allODeletionIsoNormalForm
    (criterion : AllODeletionIsoNormalFormCriterion)
    {firstSource secondSource firstTarget secondTarget : LabeledMolecule}
    (sourceIso : PhysicalLabeledMoleculeIso firstSource secondSource)
    (first : AllODeletion firstSource.data firstTarget.data)
    (second : AllODeletion secondSource.data secondTarget.data)
    (firstLabel : ∀ line : firstSource.data.incidence.Line,
      firstSource.labels line = firstTarget.labels (first.lineEquiv line))
    (secondLabel : ∀ line : secondSource.data.incidence.Line,
      secondSource.labels line = secondTarget.labels (second.lineEquiv line)) :
    PhysicalLabeledMoleculeEquivalent firstTarget secondTarget := by
  rcases criterion sourceIso.dataIso first second with ⟨normalForm⟩
  refine ⟨{ dataIso := normalForm.targetIso, label_map := ?_ }⟩
  intro firstTargetLine
  let firstSourceLine := first.lineEquiv.symm firstTargetLine
  have hfirstLine : first.lineEquiv firstSourceLine = firstTargetLine :=
    first.lineEquiv.apply_symm_apply firstTargetLine
  have hnormal := normalForm.lineEquiv_map firstSourceLine
  rw [hfirstLine] at hnormal
  calc
    secondTarget.labels
          (normalForm.targetIso.incidenceIso.lineEquiv firstTargetLine) =
        secondTarget.labels
          (second.lineEquiv
            (sourceIso.dataIso.incidenceIso.lineEquiv firstSourceLine)) := by
      rw [hnormal]
    _ = secondSource.labels
          (sourceIso.dataIso.incidenceIso.lineEquiv firstSourceLine) :=
      (secondLabel
        (sourceIso.dataIso.incidenceIso.lineEquiv firstSourceLine)).symm
    _ = firstSource.labels firstSourceLine := sourceIso.label_map firstSourceLine
    _ = firstTarget.labels (first.lineEquiv firstSourceLine) :=
      firstLabel firstSourceLine
    _ = firstTarget.labels firstTargetLine := by rw [hfirstLine]

/-- A line-coherent normal-form witness upgrades a physical labeled
isomorphism of the two sources to a physical labeled isomorphism of the
two terminal C-molecules. -/
def AllODeletionIsoNormalFormWitness.terminalPhysicalIso
    {firstSource secondSource firstTarget secondTarget : LabeledMolecule}
    {sourceIso : PhysicalLabeledMoleculeIso firstSource secondSource}
    {first : AllODeletion firstSource.data firstTarget.data}
    {second : AllODeletion secondSource.data secondTarget.data}
    (witness : AllODeletionIsoNormalFormWitness sourceIso.dataIso first
      second)
    (firstLabel : ∀ line : firstSource.data.incidence.Line,
      firstSource.labels line = firstTarget.labels (first.lineEquiv line))
    (secondLabel : ∀ line : secondSource.data.incidence.Line,
      secondSource.labels line =
        secondTarget.labels (second.lineEquiv line)) :
    PhysicalLabeledMoleculeIso firstTarget secondTarget where
  dataIso := witness.targetIso
  label_map firstTargetLine := by
    have hfirstLine : first.lineEquiv
        (first.lineEquiv.symm firstTargetLine) = firstTargetLine :=
      first.lineEquiv.apply_symm_apply firstTargetLine
    have hnormal := witness.lineEquiv_map
      (first.lineEquiv.symm firstTargetLine)
    rw [hfirstLine] at hnormal
    calc
      secondTarget.labels
            (witness.targetIso.incidenceIso.lineEquiv firstTargetLine) =
          secondTarget.labels
            (second.lineEquiv
              (sourceIso.dataIso.incidenceIso.lineEquiv
                (first.lineEquiv.symm firstTargetLine))) := by
        rw [hnormal]
      _ = secondSource.labels
            (sourceIso.dataIso.incidenceIso.lineEquiv
              (first.lineEquiv.symm firstTargetLine)) :=
        (secondLabel
          (sourceIso.dataIso.incidenceIso.lineEquiv
            (first.lineEquiv.symm firstTargetLine))).symm
      _ = firstSource.labels (first.lineEquiv.symm firstTargetLine) :=
        sourceIso.label_map (first.lineEquiv.symm firstTargetLine)
      _ = firstTarget.labels
            (first.lineEquiv (first.lineEquiv.symm firstTargetLine)) :=
        firstLabel (first.lineEquiv.symm firstTargetLine)
      _ = firstTarget.labels firstTargetLine := by rw [hfirstLine]

/-- A C-molecule admits no certified O-deletion step. -/
theorem IsCMolecule.not_oDeletion
    {source target : MoleculeData} (hC : source.IsCMolecule) :
    IsEmpty (ODeletion source target) := by
  refine ⟨fun deletion ↦ ?_⟩
  have hkind := hC deletion.site.atom
  rw [deletion.site.isO] at hkind
  cases hkind

/-- A certified O-deletion removes exactly one O-atom identity. -/
theorem ODeletion.card_targetOAtom_lt_source
    {source target : MoleculeData} (deletion : ODeletion source target) :
    Fintype.card target.incidence.OAtom <
      Fintype.card source.incidence.OAtom := by
  have hcard := OCreation.card_oAtom_eq deletion
  omega

/-- A local terminal-diamond theorem implies uniqueness, up to complete
molecule-data isomorphism, of every all-O-deleted terminal result.

The proof is a terminating Newman-style induction.  Termination is not an
extra hypothesis: each certified step removes exactly one O-atom. -/
theorem allODeletion_terminal_unique_of_terminalDiamond
    (diamond : ODeletionTerminalDiamondCriterion)
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    Nonempty (MoleculeDataIso firstTarget secondTarget) := by
  cases first with
  | done _ _ isCMolecule =>
      cases second with
      | done => exact ⟨MoleculeDataIso.refl source⟩
      | step deletion _ =>
          exact False.elim
            ((IsCMolecule.not_oDeletion isCMolecule).false deletion)
  | @step source left firstTarget firstStep firstRest =>
      cases second with
      | done _ _ isCMolecule =>
          exact False.elim
            ((IsCMolecule.not_oDeletion isCMolecule).false firstStep)
      | @step _ right secondTarget secondStep secondRest =>
          rcases diamond firstStep secondStep with
            ⟨leftNormal, rightNormal, ⟨leftCompletion⟩,
              ⟨rightCompletion⟩, ⟨middleIso⟩⟩
          have leftIso :=
            allODeletion_terminal_unique_of_terminalDiamond diamond
              firstRest leftCompletion
          have rightIso :=
            allODeletion_terminal_unique_of_terminalDiamond diamond
              rightCompletion secondRest
          rcases leftIso with ⟨leftIso⟩
          rcases rightIso with ⟨rightIso⟩
          exact ⟨(leftIso.trans middleIso).trans rightIso⟩
termination_by Fintype.card source.incidence.OAtom
decreasing_by
  · exact firstStep.card_targetOAtom_lt_source
  · exact secondStep.card_targetOAtom_lt_source

end

end Boltzmann.Molecule
