module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBStatement
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialGeometry
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeBFixedOrientation
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots

/-!
# The geometry of a two-atom `{33B}` leaf, for any well-formed molecule

Locked arXiv:2408.07818v3, Definition 7.3 (printed pp. 64–65), Definition
8.11(4) and Figure 15 (p. 71), and Proposition 9.3(2) with its Cases 1–3
(pp. 79–82): the higher atom of a C–C `{33B}` molecule carries one fixed TOP
end, the lower atom one fixed BOTTOM end, and the serial relations of these
two ends with the common bond decide the case.

The existing `Definition93OriginalComponent*Geometry` files prove this for
the canonical restriction of one complete component of a source. Here the
same argument is run for an ARBITRARY well-formed molecule `L`, reusing their
generic lemmas (`OriginalThirtyThreeFixedBoundary`,
`OriginalThirtyThreeBFixedOrientation`, `OriginalFixedPortPresentation`,
`OriginalBranchSerialSlots`).

## What is proved

* `exists_parent_bond_and_fixed_carrier`: for `L` with
  `PieceIsThirtyThreeB univ univ`, only C atoms and at most one bond: the
  unique bond `F → G`, the fixed top port of `F`, the fixed bottom port of `G`
  and the exact fixed carrier.
* `exists_anchored_presentations`: genuine branch presentations with the
  fixed top of `F` in top slot 0 and the fixed bottom of `G` in a prescribed
  bottom slot; the two serial flags read the bond slots.
* `nonempty_geometry_or_nonserial`: if moreover `L` has no empty edge, the
  intrinsic serial flags give exactly one of the four slot patterns:
  `Geometry.bothSerial` (both ends serial with the bond), `Geometry.topSerial`
  (only the top end), `Geometry.bottomSerial` (only the bottom end), or a
  `NonserialGeometry` (neither). `twoSidedGeometry` chooses it.
* `oneBond_of_degreeIn`: a two-atom C molecule whose atom `a` has degree 3,
  and degree 2 once the other atom is cut away, has at most one bond.

## Nonclaims

The at-most-one-bond hypothesis is NOT dropped: a two-atom C–C molecule with
two parallel bonds `F ⇉ G`, one fixed top end at `F` and one fixed bottom end
at `G` satisfies `PieceIsThirtyThreeB univ univ` (cutting either atom leaves
the other with degree 1), and it carries no `Geometry` and no
`NonserialGeometry` (all constructors record a unique bond). No kernel,
measure, source law or estimate is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open RawIncidence.Definition73AtomBranchPresentation

attribute [local instance] Classical.propDecidable

noncomputable section

namespace LeafGeometry

theorem fin_two_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

theorem fin_two_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl h

variable (L : MoleculeData) (lwf : L.WellFormed)

/-- The whole `{33}` molecule has a bond. -/
theorem exists_bond (shape : L.incidence.PieceIsThirtyThree Finset.univ Finset.univ) :
    ∃ bond : L.incidence.Edge, L.incidence.edgeForm bond = .bond := by
  obtain ⟨_, _, _, _, ⟨p, _, _, _, pBond, _, _, _⟩, _, _⟩ := shape
  refine ⟨L.incidence.portEdge p, ?_⟩
  rwa [L.incidence.piecePortForm_of_inside (L.incidence.segmentIntact_univ _)
    (L.incidence.segmentIntact_univ _)] at pBond

include lwf in
/-- **Parent bond and fixed carrier.** A whole two-atom C–C `{33B}` molecule
with at most one bond has a unique oriented bond `F → G`, exactly one fixed
port at each atom, the one of `F` on the top side and the one of `G` on the
bottom side, and no other fixed end. -/
theorem exists_parent_bond_and_fixed_carrier
    (shape : L.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : L.incidence.IsCMolecule)
    (oneBond : ∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
      L.incidence.edgeForm f = .bond → e = f) :
    ∃ F G : L.incidence.Atom, ∃ bond : L.incidence.Edge,
      ∃ fixedF fixedG : L.incidence.Port,
        F ≠ G ∧ (∀ atom : L.incidence.Atom, atom = F ∨ atom = G) ∧
        L.incidence.ParentVia bond F G ∧
        (∀ edge, L.incidence.edgeForm edge = .bond → edge = bond) ∧
        L.incidence.portAtom fixedF = F ∧ L.incidence.portAtom fixedG = G ∧
        L.incidence.edgeForm (L.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
        L.incidence.edgeForm (L.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
        L.incidence.portSide fixedF = .top ∧
        L.incidence.portSide fixedG = .bottom ∧
        L.incidence.portEdge fixedF ≠ L.incidence.portEdge fixedG ∧
        (∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
          edge = L.incidence.portEdge fixedF ∨ edge = L.incidence.portEdge fixedG) := by
  obtain ⟨A, B, differentAB, allAtoms, pA, pB, atA, atB, fixedA, fixedB,
      edgesDifferent, coverage⟩ :=
    OriginalThirtyThreeFixedBoundary.exists_original_fixed_pair_and_exact_carrier
      L.incidence lwf.nonemptyEndsHaveOnePort lwf.atomsHaveTwoTopPorts
      lwf.atomsHaveTwoBottomPorts shape.1
  obtain ⟨bond, bondForm⟩ := exists_bond L shape.1
  have uniqueBond : ∀ edge, L.incidence.edgeForm edge = .bond → edge = bond :=
    fun edge form => oneBond edge bond form bondForm
  let originalBond : L.incidence.BondEdge := ⟨bond, bondForm⟩
  let F := lwf.bondOrientation.parentAtom originalBond
  let G := lwf.bondOrientation.childAtom originalBond
  have parent : L.incidence.ParentVia bond F G :=
    lwf.bondOrientation.parentVia_endpoints originalBond
  have different : F ≠ G := lwf.parentAcyclic.parent_ne ⟨bond, parent⟩
  have exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G := by
    intro atom
    rcases allAtoms F with firstA | firstB <;> rcases allAtoms G with secondA | secondB
    · exact False.elim (different (firstA.trans secondA.symm))
    · exact (allAtoms atom).imp (fun h => h.trans firstA.symm) (fun h => h.trans secondB.symm)
    · rcases allAtoms atom with atFirst | atSecond
      · exact Or.inr (atFirst.trans secondA.symm)
      · exact Or.inl (atSecond.trans firstB.symm)
    · exact False.elim (different (firstB.trans secondB.symm))
  have orderedFixed : ∃ fixedF fixedG : L.incidence.Port,
      L.incidence.portAtom fixedF = F ∧ L.incidence.portAtom fixedG = G ∧
      L.incidence.edgeForm (L.incidence.portEdge fixedF) = .nonemptyEnd .fixed ∧
      L.incidence.edgeForm (L.incidence.portEdge fixedG) = .nonemptyEnd .fixed ∧
      L.incidence.portEdge fixedF ≠ L.incidence.portEdge fixedG ∧
      (∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
        edge = L.incidence.portEdge fixedF ∨ edge = L.incidence.portEdge fixedG) := by
    rcases allAtoms F with firstA | firstB
    · have secondB : G = B := by
        rcases allAtoms G with secondA | secondB
        · exact False.elim (different (firstA.trans secondA.symm))
        · exact secondB
      exact ⟨pA, pB, atA.trans firstA.symm, atB.trans secondB.symm,
        fixedA, fixedB, edgesDifferent, coverage⟩
    · have secondA : G = A := by
        rcases allAtoms G with secondA | secondB
        · exact secondA
        · exact False.elim (different (firstB.trans secondB.symm))
      refine ⟨pB, pA, atB.trans firstB.symm, atA.trans secondA.symm,
        fixedB, fixedA, edgesDifferent.symm, ?_⟩
      intro edge
      exact (coverage edge).trans or_comm
  obtain ⟨fixedF, fixedG, fixedFAtom, fixedGAtom, fixedFForm, fixedGForm,
      fixedDifferent, fixedCarrier⟩ := orderedFixed
  have fixedSides :=
    OriginalThirtyThreeBFixedOrientation.original_fixed_ports_are_parent_top_child_bottom
      L.incidence lwf.linePathWellFormed lwf.parentAcyclic
      (L.incidence.isRegular_of_isCMolecule allC) lwf.atomsHaveTwoTopPorts
      lwf.atomsHaveTwoBottomPorts shape F G bond parent uniqueBond (allC F) (allC G)
  exact ⟨F, G, bond, fixedF, fixedG, different, exhaustive, parent, uniqueBond,
    fixedFAtom, fixedGAtom, fixedFForm, fixedGForm,
    fixedSides.1 fixedF fixedFAtom fixedFForm,
    fixedSides.2 fixedG fixedGAtom fixedGForm, fixedDifferent, fixedCarrier⟩

include lwf in
/-- **Anchored presentations.** Genuine branch presentations place the fixed
top port of `F` in top slot 0 and the fixed bottom port of `G` in bottom slot
`k`; the bond then sits at bottom slot `parentSlot` of `F` and top slot
`childSlot` of `G`, and the intrinsic serial flags read these slots. -/
theorem exists_anchored_presentations (k : Fin 2)
    {F G : L.incidence.Atom} {bond : L.incidence.Edge} {fixedF fixedG : L.incidence.Port}
    (different : F ≠ G) (parent : L.incidence.ParentVia bond F G)
    (fixedFAtom : L.incidence.portAtom fixedF = F)
    (fixedGAtom : L.incidence.portAtom fixedG = G)
    (fixedFSide : L.incidence.portSide fixedF = .top)
    (fixedGSide : L.incidence.portSide fixedG = .bottom)
    {bottomPort topPort : L.incidence.Port}
    (bottomSide : L.incidence.portSide bottomPort = .bottom)
    (bottomEdge : L.incidence.portEdge bottomPort = bond)
    (topSide : L.incidence.portSide topPort = .top)
    (topEdge : L.incidence.portEdge topPort = bond) :
    ∃ (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
      (parentSlot childSlot : Fin 2),
      (presentations F).topPortAtSlot 0 = fixedF ∧
      (presentations G).bottomPortAtSlot k = fixedG ∧
      (presentations F).bottomEdgeAtSlot parentSlot = bond ∧
      (presentations G).topEdgeAtSlot childSlot = bond ∧
      (L.incidence.SerialPortsAt fixedF bottomPort ↔ parentSlot = 0) ∧
      (L.incidence.SerialPortsAt fixedG topPort ↔ childSlot = k) := by
  have hpath := lwf.linePathWellFormed
  obtain ⟨firstPresentation, firstAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      L.incidence hpath lwf.atomsHaveTwoBottomPorts F fixedF .top fixedFAtom fixedFSide 0
  obtain ⟨secondPresentation, secondAnchor⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      L.incidence hpath lwf.atomsHaveTwoBottomPorts G fixedG .bottom fixedGAtom fixedGSide k
  let base : L.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty L.incidence
      hpath lwf.atomsHaveTwoBottomPorts atom).some
  let presentations : L.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update base F firstPresentation) G secondPresentation
  have atFirst : presentations F = firstPresentation := by
    dsimp only [presentations]
    rw [Function.update_of_ne different, Function.update_self]
  have atSecond : presentations G = secondPresentation :=
    Function.update_self G secondPresentation (Function.update base F firstPresentation)
  have firstRead : (presentations F).topPortAtSlot 0 = fixedF := by
    rw [atFirst]
    exact firstAnchor
  have secondRead : (presentations G).bottomPortAtSlot k = fixedG := by
    rw [atSecond]
    exact secondAnchor
  obtain ⟨parentSlot, parentRead, _⟩ :=
    L.incidence.existsUnique_definition73ParentBottomSlot_of_parentVia hpath presentations parent
  obtain ⟨childSlot, childRead, _⟩ :=
    L.incidence.existsUnique_definition73ChildTopSlot_of_parentVia hpath presentations parent
  have parentPort : (presentations F).bottomPortAtSlot parentSlot = bottomPort := by
    have member := (L.incidence.mem_bottomPortsAt F _).mp
      ((presentations F).bottomPortAtSlot_mem parentSlot)
    exact L.incidence.port_eq_of_portEdge_of_portSide hpath parentRead member.2
      bottomEdge bottomSide
  have childPort : (presentations G).topPortAtSlot childSlot = topPort := by
    have member := (L.incidence.mem_topPortsAt G _).mp
      ((presentations G).topPortAtSlot_mem childSlot)
    exact L.incidence.port_eq_of_portEdge_of_portSide hpath childRead member.2
      topEdge topSide
  refine ⟨presentations, parentSlot, childSlot, firstRead, secondRead, parentRead, childRead,
    ?_, ?_⟩
  · have flag := OriginalBranchSerialSlots.serial_iff_slot_eq L.incidence hpath F
      (presentations F) parentSlot 0
    rw [parentPort, firstRead] at flag
    exact ⟨fun serial => flag.mp (L.incidence.serialPortsAt_symm serial),
      fun equal => L.incidence.serialPortsAt_symm (flag.mpr equal)⟩
  · have flag := OriginalBranchSerialSlots.serial_iff_slot_eq L.incidence hpath G
      (presentations G) k childSlot
    rw [secondRead, childPort] at flag
    exact ⟨fun serial => (flag.mp serial).symm, fun equal => flag.mpr equal.symm⟩

/-- The fixed carrier read on the anchored slots. -/
theorem fixed_shape_of_reads
    {presentations : L.incidence.Definition73AtomBranchPresentationFamily}
    {F G : L.incidence.Atom} {fixedF fixedG : L.incidence.Port} {k : Fin 2}
    (firstRead : (presentations F).topPortAtSlot 0 = fixedF)
    (secondRead : (presentations G).bottomPortAtSlot k = fixedG)
    (fixedCarrier : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = L.incidence.portEdge fixedF ∨ edge = L.incidence.portEdge fixedG) :
    ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot k := by
  intro edge
  have first : (presentations F).topEdgeAtSlot 0 = L.incidence.portEdge fixedF :=
    congrArg L.incidence.portEdge firstRead
  have second : (presentations G).bottomEdgeAtSlot k = L.incidence.portEdge fixedG :=
    congrArg L.incidence.portEdge secondRead
  rw [first, second]
  exact fixedCarrier edge

/-- **The four slot patterns are exhaustive.** A whole two-atom C–C `{33B}`
molecule with at most one bond and no empty edge carries a serial geometry
(printed Cases 1, 2 and reflected 2) or a nonserial geometry (printed
Case 3), chosen by the intrinsic serial flags of its two fixed ends. -/
theorem nonempty_geometry_or_nonserial
    (shape : L.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : L.incidence.IsCMolecule)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (oneBond : ∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
      L.incidence.edgeForm f = .bond → e = f) :
    Nonempty (Geometry L lwf) ∨ Nonempty (NonserialGeometry L lwf) := by
  obtain ⟨F, G, bond, fixedF, fixedG, different, exhaustive, parent, uniqueBond,
      fixedFAtom, fixedGAtom, _fixedFForm, _fixedGForm, fixedFSide, fixedGSide,
      _fixedDifferent, fixedCarrier⟩ :=
    exists_parent_bond_and_fixed_carrier L lwf shape allC oneBond
  obtain ⟨bottomPort, topPort, _, bottomSide, bottomEdge, _, topSide, topEdge⟩ :=
    L.incidence.exists_ports_of_parentVia parent
  have anchored := fun k : Fin 2 => exists_anchored_presentations L lwf k different parent
    fixedFAtom fixedGAtom fixedFSide fixedGSide bottomSide bottomEdge topSide topEdge
  by_cases firstSerial : L.incidence.SerialPortsAt fixedF bottomPort
  · by_cases secondSerial : L.incidence.SerialPortsAt fixedG topPort
    · -- printed Case 1
      obtain ⟨presentations, parentSlot, childSlot, firstRead, secondRead, parentRead,
          childRead, parentFlag, childFlag⟩ := anchored 0
      have parentZero : parentSlot = 0 := parentFlag.mp firstSerial
      have childZero : childSlot = 0 := childFlag.mp secondSerial
      rw [parentZero] at parentRead
      rw [childZero] at childRead
      exact Or.inl ⟨.bothSerial F G different exhaustive presentations bond parent.1 uniqueBond
        parentRead childRead (fixed_shape_of_reads L firstRead secondRead fixedCarrier)
        noEmpty (allC F) (allC G)⟩
    · -- printed Case 2
      obtain ⟨presentations, parentSlot, childSlot, firstRead, secondRead, parentRead,
          childRead, parentFlag, childFlag⟩ := anchored 1
      have parentZero : parentSlot = 0 := parentFlag.mp firstSerial
      have childZero : childSlot = 0 :=
        fin_two_eq_zero_of_ne_one fun equal => secondSerial (childFlag.mpr equal)
      rw [parentZero] at parentRead
      rw [childZero] at childRead
      exact Or.inl ⟨.topSerial F G different exhaustive presentations bond parent.1 uniqueBond
        parentRead childRead (fixed_shape_of_reads L firstRead secondRead fixedCarrier)
        noEmpty (allC F) (allC G)⟩
  · by_cases secondSerial : L.incidence.SerialPortsAt fixedG topPort
    · -- reflected Case 2
      obtain ⟨presentations, parentSlot, childSlot, firstRead, secondRead, parentRead,
          childRead, parentFlag, childFlag⟩ := anchored 1
      have parentOne : parentSlot = 1 :=
        fin_two_eq_one_of_ne_zero fun equal => firstSerial (parentFlag.mpr equal)
      have childOne : childSlot = 1 := childFlag.mp secondSerial
      rw [parentOne] at parentRead
      rw [childOne] at childRead
      exact Or.inl ⟨.bottomSerial F G different exhaustive presentations bond parent.1
        uniqueBond parentRead childRead
        (fixed_shape_of_reads L firstRead secondRead fixedCarrier)
        noEmpty (allC F) (allC G)⟩
    · -- printed Case 3
      obtain ⟨presentations, parentSlot, childSlot, firstRead, secondRead, parentRead,
          childRead, parentFlag, childFlag⟩ := anchored 1
      have parentOne : parentSlot = 1 :=
        fin_two_eq_one_of_ne_zero fun equal => firstSerial (parentFlag.mpr equal)
      have childZero : childSlot = 0 :=
        fin_two_eq_zero_of_ne_one fun equal => secondSerial (childFlag.mpr equal)
      rw [parentOne] at parentRead
      rw [childZero] at childRead
      exact Or.inr ⟨{
        F := F
        G := G
        different := different
        exhaustive := exhaustive
        presentations := presentations
        bond := bond
        bondForm := parent.1
        uniqueBond := uniqueBond
        firstBond := parentRead
        secondBond := childRead
        fixed_shape := fixed_shape_of_reads L firstRead secondRead fixedCarrier
        noEmpty := noEmpty
        hCF := allC F
        hCG := allC G }⟩

/-- **The chosen geometry** of a whole two-atom C–C `{33B}` molecule with at
most one bond and no empty edge: a serial geometry when one exists, otherwise
the nonserial one. -/
def twoSidedGeometry
    (shape : L.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : L.incidence.IsCMolecule)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (oneBond : ∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
      L.incidence.edgeForm f = .bond → e = f) :
    Geometry L lwf ⊕ NonserialGeometry L lwf :=
  if h : Nonempty (Geometry L lwf) then Sum.inl (Classical.choice h)
  else Sum.inr (Classical.choice
    ((nonempty_geometry_or_nonserial L lwf shape allC noEmpty oneBond).resolve_left h))

/-! ## At most one bond, from degrees -/

/-- A port of a C atom that is not fixed after cutting every other atom away
is not fixed in the whole molecule. -/
theorem nonFixed_univ_of_nonFixed_singleton (allC : L.incidence.IsCMolecule)
    {a : L.incidence.Atom} {p : L.incidence.Port}
    (member : p ∈ L.incidence.nonFixedPortsIn {a} a) :
    p ∈ L.incidence.nonFixedPortsIn Finset.univ a := by
  obtain ⟨owner, notFixed⟩ := (L.incidence.mem_nonFixedPortsIn _ _ _).mp member
  refine (L.incidence.mem_nonFixedPortsIn _ _ _).mpr ⟨owner, ?_⟩
  rw [L.incidence.portForm_univ]
  intro fixed
  apply notFixed
  by_cases intact : L.incidence.SegmentIntact {a} (L.incidence.portEdge p)
  · rw [L.incidence.portForm_of_intact intact]
    exact fixed
  · exact L.incidence.portForm_of_broken_cAtom intact (allC _)

include lwf in
/-- **At most one bond.** In a two-atom C molecule, if the atom `a` has degree
3 and keeps degree 2 once the other atom is cut away, then the molecule has
at most one bond: every bond has a port at `a` that becomes fixed. -/
theorem oneBond_of_degreeIn (allC : L.incidence.IsCMolecule)
    {a b : L.incidence.Atom} (exhaustive : ∀ atom, atom = a ∨ atom = b)
    (whole : L.incidence.degreeIn Finset.univ a = 3)
    (cut : L.incidence.degreeIn {a} a = 2) :
    ∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
      L.incidence.edgeForm f = .bond → e = f := by
  have bondPorts : ∀ e, L.incidence.edgeForm e = .bond → ∃ p q : L.incidence.Port,
      L.incidence.portAtom p = a ∧ L.incidence.portAtom q ≠ a ∧
        L.incidence.portEdge p = e ∧ L.incidence.portEdge q = e := by
    intro e form
    let be : L.incidence.BondEdge := ⟨e, form⟩
    have parent := lwf.bondOrientation.parentVia_endpoints be
    have different := lwf.parentAcyclic.parent_ne ⟨e, parent⟩
    obtain ⟨bp, tp, bpAtom, _, bpEdge, tpAtom, _, tpEdge⟩ :=
      L.incidence.exists_ports_of_parentVia parent
    rcases exhaustive (lwf.bondOrientation.parentAtom be) with hp | hp
    · refine ⟨bp, tp, bpAtom.trans hp, ?_, bpEdge, tpEdge⟩
      rw [tpAtom, ← hp]
      exact Ne.symm different
    · rcases exhaustive (lwf.bondOrientation.childAtom be) with hc | hc
      · refine ⟨tp, bp, tpAtom.trans hc, ?_, tpEdge, bpEdge⟩
        rw [bpAtom, ← hc]
        exact different
      · exact absurd (hp.trans hc.symm) different
  let P := (L.incidence.portsAtAtom a).filter
    (fun p => L.incidence.edgeForm (L.incidence.portEdge p) = .bond)
  have memP : ∀ p, p ∈ P ↔ L.incidence.portAtom p = a ∧
      L.incidence.edgeForm (L.incidence.portEdge p) = .bond := by
    intro p
    simp only [P, Finset.mem_filter, L.incidence.mem_portsAtAtom]
  have Psub : P ⊆ L.incidence.nonFixedPortsIn Finset.univ a := by
    intro p member
    obtain ⟨owner, form⟩ := (memP p).mp member
    refine (L.incidence.mem_nonFixedPortsIn _ _ _).mpr ⟨owner, ?_⟩
    rw [L.incidence.portForm_univ, form]
    exact fun h => EdgeForm.noConfusion h
  have cutSub : L.incidence.nonFixedPortsIn {a} a ⊆ L.incidence.nonFixedPortsIn Finset.univ a :=
    fun p member => nonFixed_univ_of_nonFixed_singleton L allC member
  have disjoint : Disjoint P (L.incidence.nonFixedPortsIn {a} a) := by
    refine Finset.disjoint_left.mpr fun p memberP memberCut => ?_
    obtain ⟨owner, form⟩ := (memP p).mp memberP
    obtain ⟨_, notFixed⟩ := (L.incidence.mem_nonFixedPortsIn _ _ _).mp memberCut
    obtain ⟨_, q, _, qAtom, _, qEdge⟩ := bondPorts _ form
    have broken : ¬ L.incidence.SegmentIntact {a} (L.incidence.portEdge p) := by
      intro intact
      have onSegment : L.incidence.portAtom q ∈ L.incidence.segmentAtoms (L.incidence.portEdge p) := by
        rw [← qEdge]
        exact L.incidence.portAtom_mem_segmentAtoms q
      exact qAtom (Finset.mem_singleton.mp (intact onSegment))
    exact notFixed (L.incidence.portForm_of_broken_cAtom broken (allC _))
  have count : P.card + (L.incidence.nonFixedPortsIn {a} a).card ≤
      (L.incidence.nonFixedPortsIn Finset.univ a).card := by
    rw [← Finset.card_union_of_disjoint disjoint]
    exact Finset.card_le_card (Finset.union_subset Psub cutSub)
  have wholeCard : (L.incidence.nonFixedPortsIn Finset.univ a).card = 3 := whole
  have cutCard : (L.incidence.nonFixedPortsIn {a} a).card = 2 := cut
  have atMostOne : P.card ≤ 1 := by omega
  intro e f eForm fForm
  obtain ⟨pe, _, peAtom, _, peEdge, _⟩ := bondPorts e eForm
  obtain ⟨pf, _, pfAtom, _, pfEdge, _⟩ := bondPorts f fForm
  have same := Finset.card_le_one.mp atMostOne pe
    ((memP pe).mpr ⟨peAtom, by rw [peEdge]; exact eForm⟩) pf
    ((memP pf).mpr ⟨pfAtom, by rw [pfEdge]; exact fForm⟩)
  rw [← peEdge, ← pfEdge, same]

end LeafGeometry

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
