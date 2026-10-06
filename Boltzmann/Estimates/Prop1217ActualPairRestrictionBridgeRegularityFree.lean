module

public import Boltzmann.Estimates.Prop1217ActualPairRestrictionMarkedBridge
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty

/-!
# The literal original pair of a weak-good `{44}`, without regularity

Locked arXiv:2408.07818v3, Definition 9.4(3d) (printed p. 83), Definition
8.11 (printed p. 71) and Proposition 9.3(3) (printed pp. 78--79/83).

Restrict the original whole `{44}` source to the complete component of an
actual original bond, as in `Prop1217ActualPairRestrictionMarkedBridge`, but
WITHOUT the regularity after fixing of the two selected ends. The marked
molecule of an irregular weak-good `{44}` is not regular, so neither the
marked regularity nor the marked unique-bond and seven-edge theorems (which
need it) apply. Instead:

* the unique bond is derived on the UNMARKED source, which is full (hence
  regular): the raw Definition 9.4 reading `IsThirtyThreeAAfterFixing`
  (either orientation) lowers the survivor's degree from four to three when
  the other atom is cut, so exactly one port of the survivor is newly fixed;
  every bond produces a distinct newly fixed port
  (`bond_unique_of_fortyFour_cut`, the `{33A}` argument of
  `OriginalThirtyThreeAUniqueBond` with degrees four and three);
* the canonical singleton restriction to the bond's component has two atoms,
  one bond and no empty edge, hence exactly seven edges;
* the raw afterfix reading of either orientation is transported to the
  native pair literally.

No regularity, target shape, seven-edge, unique-bond or integral-success
premise is supplied. Empty source spectators stay outside this component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualPairRestrictionBridgeRegularityFree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere

noncomputable section

/-! ## The unique bond of a whole `{44}` with a degree-three cut -/

section UniqueBond

private theorem whole_pieceDegree_eq_degreeIn (M : RawIncidence) (atom : M.Atom) :
    M.pieceDegree Finset.univ Finset.univ atom = M.degreeIn Finset.univ atom := by
  have ports : M.nonFixedPiecePortsIn Finset.univ Finset.univ atom =
      M.nonFixedPortsIn Finset.univ atom := by
    ext port
    rw [M.mem_nonFixedPiecePortsIn, M.mem_nonFixedPortsIn,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _),
      M.portForm_univ]
  exact congrArg Finset.card ports

private theorem newlyFixed_of_removed_segment
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (regular : M.IsRegular)
    (removed survivor : M.Atom) (different : removed ≠ survivor)
    (port : M.Port) (atSurvivor : M.portAtom port = survivor)
    (removedOnSegment : removed ∈ M.segmentAtoms (M.portEdge port))
    (fixedSide : M.atomKind survivor = .C ∨ M.portSide port = .bottom) :
    port ∈ M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor := by
  have survivorOnSegment : survivor ∈ M.segmentAtoms (M.portEdge port) := by
    simpa only [atSurvivor] using M.portAtom_mem_segmentAtoms port
  have broken : ¬ M.SegmentIntact (Finset.univ.erase removed) (M.portEdge port) := by
    intro intact
    exact (Finset.mem_erase.mp (intact removedOnSegment)).1 rfl
  refine (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨atSurvivor, ?_, ?_⟩
  · rw [M.portForm_univ]
    exact M.edgeForm_ne_fixed_of_two_atoms hpath regular removedOnSegment
      survivorOnSegment different (M.sameMaximalOvSegment_refl _)
  · rcases fixedSide with kind | side
    · exact M.portForm_of_broken_cAtom broken (by rw [atSurvivor]; exact kind)
    · cases kind : M.atomKind survivor with
      | C => exact M.portForm_of_broken_cAtom broken (by rw [atSurvivor]; exact kind)
      | O => exact M.portForm_of_broken_oAtom_bottom broken (by rw [atSurvivor]; exact kind) side

private theorem ports_eq_of_one_newlyFixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (regular : M.IsRegular)
    (removed survivor : M.Atom) (different : removed ≠ survivor)
    (one : (M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor).card = 1)
    (p q : M.Port) (pAtom : M.portAtom p = survivor) (qAtom : M.portAtom q = survivor)
    (sameSide : M.portSide p = M.portSide q)
    (pRemoved : removed ∈ M.segmentAtoms (M.portEdge p))
    (qRemoved : removed ∈ M.segmentAtoms (M.portEdge q)) : p = q := by
  have unique : ∀ a ∈ M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor,
      ∀ b ∈ M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor, a = b := by
    obtain ⟨onlyPort, allPorts⟩ := Finset.card_eq_one.mp one
    intro a ha b hb
    rw [allPorts, Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  cases kind : M.atomKind survivor with
  | C =>
      exact unique p (newlyFixed_of_removed_segment M hpath regular removed survivor
        different p pAtom pRemoved (Or.inl kind)) q
        (newlyFixed_of_removed_segment M hpath regular removed survivor
          different q qAtom qRemoved (Or.inl kind))
  | O =>
      cases pSide : M.portSide p with
      | bottom =>
          exact unique p (newlyFixed_of_removed_segment M hpath regular removed survivor
            different p pAtom pRemoved (Or.inr pSide)) q
            (newlyFixed_of_removed_segment M hpath regular removed survivor
              different q qAtom qRemoved (Or.inr (sameSide.symm.trans pSide)))
      | top =>
          have qSide : M.portSide q = .top := sameSide.symm.trans pSide
          let pTop : M.Definition73TopPortAt survivor :=
            ⟨p, (M.mem_topPortsAt _ _).mpr ⟨pAtom, pSide⟩⟩
          let qTop : M.Definition73TopPortAt survivor :=
            ⟨q, (M.mem_topPortsAt _ _).mpr ⟨qAtom, qSide⟩⟩
          let pBottom := M.definition73BottomPartner hpath pTop
          let qBottom := M.definition73BottomPartner hpath qTop
          have bottomMember : ∀ top : M.Definition73TopPortAt survivor,
              removed ∈ M.segmentAtoms (M.portEdge top.1) →
              (M.definition73BottomPartner hpath top).1 ∈
                M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor := by
            intro top removedOnTop
            let bottom := M.definition73BottomPartner hpath top
            have topInfo := (M.mem_topPortsAt _ _).mp top.2
            have bottomInfo := (M.mem_bottomPortsAt _ _).mp bottom.2
            have serial := M.definition73SerialPairAt_bottomPartner hpath top
            have sameSegment : M.SameMaximalOvSegment (M.portEdge top.1)
                (M.portEdge bottom.1) := by
              apply M.sameMaximalOvSegment_of_serialPortsAt (by rw [topInfo.1]; exact kind)
              refine ⟨topInfo.1.trans bottomInfo.1.symm, ?_, serial.2.2.symm⟩
              rw [topInfo.2, bottomInfo.2]
              exact fun equal => Side.noConfusion equal
            have removedOnBottom : removed ∈ M.segmentAtoms (M.portEdge bottom.1) := by
              rw [← M.segmentAtoms_congr sameSegment]
              exact removedOnTop
            exact newlyFixed_of_removed_segment M hpath regular removed survivor
              different bottom.1 bottomInfo.1 removedOnBottom (Or.inr bottomInfo.2)
          have bottomEqual : pBottom = qBottom := Subtype.ext
            (unique _ (bottomMember pTop pRemoved) _ (bottomMember qTop qRemoved))
          have topEqual : pTop = qTop := by
            have equal := congrArg (M.definition73TopPartner hpath) bottomEqual
            simpa only [pBottom, qBottom, M.definition73TopPartner_bottomPartner] using equal
          exact congrArg Subtype.val topEqual

private theorem oriented_between_only_atoms
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (removed survivor : M.Atom)
    (exhaustive : ∀ atom : M.Atom, atom = removed ∨ atom = survivor)
    (edge : M.Edge) (bond : M.edgeForm edge = .bond) :
    M.ParentVia edge removed survivor ∨ M.ParentVia edge survivor removed := by
  let certified : M.BondEdge := ⟨edge, bond⟩
  have endpoints := hpath.bondOrientation.parentVia_endpoints certified
  have different := hacyclic.parent_ne ⟨edge, endpoints⟩
  rcases exhaustive (hpath.bondOrientation.parentAtom certified) with parent | parent
  · rcases exhaustive (hpath.bondOrientation.childAtom certified) with child | child
    · exact False.elim (different (parent.trans child.symm))
    · exact Or.inl (by simpa only [parent, child] using endpoints)
  · rcases exhaustive (hpath.bondOrientation.childAtom certified) with child | child
    · exact Or.inr (by simpa only [parent, child] using endpoints)
    · exact False.elim (different (parent.trans child.symm))

/-- **The unique bond of a whole `{44}` whose survivor keeps degree three
after the other atom is cut.** On a regular molecule (for instance a full
one) with exactly the two atoms `removed` and `survivor`, if cutting
`removed` lowers the survivor's degree from four to three, then every bond
is the given bond: each bond produces a distinct newly fixed port of the
survivor. No regularity after fixing, seven-edge count or NoTwoOvSegments
premise is used. -/
theorem bond_unique_of_fortyFour_cut
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular)
    (removed survivor : M.Atom) (different : removed ≠ survivor)
    (exhaustive : ∀ atom : M.Atom, atom = removed ∨ atom = survivor)
    (wholeDegree : M.pieceDegree Finset.univ Finset.univ survivor = 4)
    (cutDegree : M.pieceDegree (Finset.univ.erase removed) {survivor} survivor = 3)
    (bond : M.Edge) (bondForm : M.edgeForm bond = .bond) :
    ∀ edge : M.Edge, M.edgeForm edge = .bond → edge = bond := by
  have survivorDegree : M.degreeIn Finset.univ survivor = 4 :=
    (whole_pieceDegree_eq_degreeIn M survivor).symm.trans wholeDegree
  have cutDegreeIn : M.degreeIn (Finset.univ.erase removed) survivor = 3 :=
    (M.pieceDegree_singleton hpath regular _ survivor).symm.trans cutDegree
  have survivorRemains : survivor ∈ (Finset.univ.erase removed : Finset M.Atom) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact different.symm
  have one : (M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor).card = 1 := by
    have degreeLaw := M.degreeIn_add_card_newlyFixedPortsAt hpath regular
      (Finset.erase_subset removed Finset.univ) survivorRemains
    omega
  intro edge edgeBond
  have sameDirectionEqual : ∀ (side : Side) (e f : M.Edge),
      M.EdgeAtAtomOnSide survivor side e →
      M.EdgeAtAtomOnSide survivor side f →
      removed ∈ M.segmentAtoms e →
      removed ∈ M.segmentAtoms f → e = f := by
    intro side e f eIncidence fIncidence eRemoved fRemoved
    obtain ⟨q, qAtom, qSide, qEdge⟩ :=
      (M.edgeAtAtomOnSide_iff survivor side e).mp eIncidence
    obtain ⟨r, rAtom, rSide, rEdge⟩ :=
      (M.edgeAtAtomOnSide_iff survivor side f).mp fIncidence
    have equal := ports_eq_of_one_newlyFixed M hpath regular removed survivor different
      one q r qAtom rAtom (qSide.trans rSide.symm)
      (by simpa only [qEdge] using eRemoved)
      (by simpa only [rEdge] using fRemoved)
    exact qEdge.symm.trans ((congrArg M.portEdge equal).trans rEdge)
  have removedMember : ∀ (e : M.Edge) (side : Side),
      M.EdgeAtAtomOnSide removed side e → removed ∈ M.segmentAtoms e := by
    intro e side incidence
    obtain ⟨q, qAtom, _, qEdge⟩ := (M.edgeAtAtomOnSide_iff removed side e).mp incidence
    simpa only [qAtom, qEdge] using M.portAtom_mem_segmentAtoms q
  rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
      edge edgeBond with edgeForward | edgeBackward
  · rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
        bond bondForm with bondForward | bondBackward
    · exact sameDirectionEqual .top edge bond edgeForward.2.2 bondForward.2.2
        (removedMember _ .bottom edgeForward.2.1)
        (removedMember _ .bottom bondForward.2.1)
    · exact False.elim (hacyclic.precedes_asymm
        (M.precedes_of_parent ⟨edge, edgeForward⟩)
        (M.precedes_of_parent ⟨bond, bondBackward⟩))
  · rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
        bond bondForm with bondForward | bondBackward
    · exact False.elim (hacyclic.precedes_asymm
        (M.precedes_of_parent ⟨edge, edgeBackward⟩)
        (M.precedes_of_parent ⟨bond, bondForward⟩))
    · exact sameDirectionEqual .bottom edge bond edgeBackward.2.1 bondBackward.2.1
        (removedMember _ .top edgeBackward.2.2)
        (removedMember _ .top bondBackward.2.2)

/-- Two atoms, one bond and no empty edge give exactly seven edges. -/
theorem edgeCount_eq_seven_of_two_atoms_unique_bond
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (bond : M.Edge) (bondForm : M.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : M.Edge, M.edgeForm edge = .bond → edge = bond)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd) :
    M.edgeCount = 7 := by
  have two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have bondSet : M.bondEdges = {bond} := by
    ext edge
    simp only [M.mem_bondEdges, Finset.mem_singleton]
    exact ⟨uniqueBond edge, fun equal => equal.symm ▸ bondForm⟩
  have emptySet : M.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noEmpty edge ((M.mem_emptyEndEdges edge).mp member)
  have edgeCount := M.card_edge_eq_two_mul_card_atom_add_card_line hpath top bottom
  have bondCount := M.card_bondEdges_add_card_line hpath top bottom
  simp only [Identity.card, two] at edgeCount bondCount
  rw [bondSet, Finset.card_singleton, emptySet, Finset.card_empty] at bondCount
  omega

end UniqueBond

/-! ## Readers of the canonical restriction (copies of the private readers of
`Prop1217ActualPairRestrictionMarkedBridge`) -/

private theorem whole_pair_portForm
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (F G : M.Atom) (wholePair : ({F, G} : Finset M.Atom) = Finset.univ)
    (p : M.Port) :
    (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) := by
  unfold pairPiece
  rw [wholePair]
  exact (CutComponent.piece_remainderOf_portForm M path acyclic regular
    Finset.univ Finset.univ (Finset.mem_univ _)).trans
      (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _))

private theorem whole_four_degree
    (M : RawIncidence) (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (atom : M.Atom) : M.pieceDegree Finset.univ Finset.univ atom = 4 := by
  obtain ⟨first, second, _different, allAtoms, _bond, firstDegree, secondDegree⟩ := shape
  have member : atom ∈ ({first, second} : Finset M.Atom) := by
    rw [← allAtoms]
    exact Finset.mem_univ _
  rcases Finset.mem_insert.mp member with firstEq | member
  · exact firstEq.symm ▸ firstDegree
  · exact (Finset.mem_singleton.mp member).symm ▸ secondDegree

private theorem pair_parentVia
    (source : MoleculeData) (wf : source.WellFormed)
    (F G : source.incidence.Atom)
    (wholePair : ({F, G} : Finset source.incidence.Atom) = Finset.univ)
    (bond : source.incidence.Edge) (bondForm : source.incidence.edgeForm bond = .bond) :
    source.incidence.ParentVia bond F G ∨ source.incidence.ParentVia bond G F := by
  let certified : source.incidence.BondEdge := ⟨bond, bondForm⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive (atom : source.incidence.Atom) : atom = F ∨ atom = G := by
    have member : atom ∈ ({F, G} : Finset source.incidence.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact False.elim (different (parent.trans child.symm))
    · exact Or.inl (by simpa only [parent, child] using endpoints)
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact Or.inr (by simpa only [parent, child] using endpoints)
    · exact False.elim (different (parent.trans child.symm))

private theorem whole_bond_of_parentVia
    (M : RawIncidence) (bond : M.Edge) (parent child : M.Atom)
    (incidence : M.ParentVia bond parent child) :
    M.PieceBondBetween Finset.univ Finset.univ parent child := by
  obtain ⟨p, parentOwner, parentSide, parentEdge⟩ :=
    (M.edgeAtAtomOnSide_iff parent .bottom bond).mp incidence.2.1
  obtain ⟨q, childOwner, childSide, childEdge⟩ :=
    (M.edgeAtAtomOnSide_iff child .top bond).mp incidence.2.2
  refine ⟨p, q, parentOwner, childOwner, ?_, ?_, ?_, ?_⟩
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm parentEdge).trans incidence.1)
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm childEdge).trans incidence.1)
  · refine Or.inl ⟨parentSide, bond, incidence.2.2, ?_⟩
    rw [parentEdge]
  · refine Or.inr ⟨childSide, bond, incidence.2.1, ?_⟩
    rw [childEdge]

section RestrictionReaders

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

private theorem port_owner_iff
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a ↔
      source.incidence.portAtom p.1 = a.1 := by
  rw [r.portAtom_map]
  constructor
  · intro same
    exact congrArg Subtype.val (r.atomEquiv.injective same)
  · intro same
    exact congrArg r.atomEquiv (Subtype.ext same)

private theorem whole_piece_portForm_map
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components) :
    target.incidence.piecePortForm Finset.univ Finset.univ (r.portEquiv p) =
      source.incidence.piecePortForm Finset.univ Finset.univ p.1 := by
  calc
    _ = target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv p)) :=
      target.incidence.piecePortForm_of_inside
        (target.incidence.segmentIntact_univ _) (target.incidence.segmentIntact_univ _)
    _ = source.incidence.edgeForm (source.incidence.portEdge p.1) := by
      rw [r.portEdge_map, r.edgeForm_map]
      rfl
    _ = _ := (source.incidence.piecePortForm_of_inside
      (source.incidence.segmentIntact_univ _) (source.incidence.segmentIntact_univ _)).symm

private theorem whole_piece_degree_map
    (r : ComponentRestrictionRealization source target components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.pieceDegree Finset.univ Finset.univ (r.atomEquiv a) =
      source.incidence.pieceDegree Finset.univ Finset.univ a.1 := by
  unfold RawIncidence.pieceDegree
  apply Finset.card_bij (fun q _ => (r.portEquiv.symm q).1)
  · intro q member
    obtain ⟨nativeOwner, nativeNonFixed⟩ :=
      (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := r.portEquiv.symm q
    have mappedOwner : target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a := by
      simpa only [p, Equiv.apply_symm_apply] using nativeOwner
    have owner := (port_owner_iff r p a).mp mappedOwner
    refine (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr ⟨owner, ?_⟩
    intro fixed
    have mappedFixed := (whole_piece_portForm_map r p).trans fixed
    apply nativeNonFixed
    simpa only [p, Equiv.apply_symm_apply] using mappedFixed
  · intro first _ second _ same
    exact r.portEquiv.symm.injective (Subtype.ext same)
  · intro q member
    obtain ⟨owner, nonFixed⟩ :=
      (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := ComponentRestrictionConstruction.portAtRetainedAtom components a q owner
    refine ⟨r.portEquiv p, ?_, ?_⟩
    · refine (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr
        ⟨(port_owner_iff r p a).mpr owner, ?_⟩
      intro fixed
      exact nonFixed ((whole_piece_portForm_map r p).symm.trans fixed)
    · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply p)

private theorem whole_pair_map
    (r : ComponentRestrictionRealization source target components)
    (F G : ComponentRestrictionAtom source components)
    (wholePair : ({F.1, G.1} : Finset source.incidence.Atom) = Finset.univ) :
    ({r.atomEquiv F, r.atomEquiv G} : Finset target.incidence.Atom) = Finset.univ := by
  apply Finset.ext
  intro atom
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    let original := r.atomEquiv.symm atom
    have member : original.1 ∈ ({F.1, G.1} : Finset source.incidence.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    rcases Finset.mem_insert.mp member with firstEq | member
    · apply Finset.mem_insert.mpr
      left
      have same : original = F := Subtype.ext firstEq
      exact (r.atomEquiv.apply_symm_apply atom).symm.trans (congrArg r.atomEquiv same)
    · apply Finset.mem_insert.mpr
      right
      apply Finset.mem_singleton.mpr
      have same : original = G := Subtype.ext (Finset.mem_singleton.mp member)
      exact (r.atomEquiv.apply_symm_apply atom).symm.trans (congrArg r.atomEquiv same)

private theorem serial_ports_iff
    (r : ComponentRestrictionRealization source target components)
    (p q : ComponentRestrictionPort source components) :
    target.incidence.SerialPortsAt (r.portEquiv p) (r.portEquiv q) ↔
      source.incidence.SerialPortsAt p.1 q.1 := by
  unfold RawIncidence.SerialPortsAt
  rw [r.portAtom_map, r.portAtom_map, r.portSide_map, r.portSide_map,
    r.portEdge_map, r.portEdge_map, r.lineOfEdge_map, r.lineOfEdge_map]
  constructor
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg Subtype.val (r.atomEquiv.injective owner), side,
      congrArg Subtype.val (r.lineEquiv.injective line)⟩
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg r.atomEquiv (Subtype.ext owner), side,
      congrArg r.lineEquiv (Subtype.ext line)⟩

private theorem fixed_piece_port_mem_iff
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (p : ComponentRestrictionPort source components) :
    r.portEquiv p ∈ target.incidence.fixedPiecePortsAt
        (Finset.univ.erase (r.atomEquiv removed))
        {r.atomEquiv survivor} (r.atomEquiv survivor) ↔
      p.1 ∈ source.incidence.fixedPiecePortsAt
        (Finset.univ.erase removed.1) {survivor.1} survivor.1 := by
  constructor
  · intro member
    obtain ⟨nativeOwner, nativeFixed⟩ :=
      (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
    have owner := (port_owner_iff r p survivor).mp nativeOwner
    exact (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨owner, (r.p1217_erase_singleton_piecePortForm removed survivor p owner).symm.trans
        nativeFixed⟩
  · intro member
    obtain ⟨owner, fixed⟩ := (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
    exact (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨(port_owner_iff r p survivor).mpr owner,
        (r.p1217_erase_singleton_piecePortForm removed survivor p owner).trans fixed⟩

private theorem inserted_fixed_member_reflect
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (last p : ComponentRestrictionPort source components)
    (member : r.portEquiv p ∈ insert (r.portEquiv last)
      (target.incidence.fixedPiecePortsAt
        (Finset.univ.erase (r.atomEquiv removed))
        {r.atomEquiv survivor} (r.atomEquiv survivor))) :
    p.1 ∈ insert last.1 (source.incidence.fixedPiecePortsAt
      (Finset.univ.erase removed.1) {survivor.1} survivor.1) := by
  apply Finset.mem_insert.mpr
  rcases Finset.mem_insert.mp member with same | fixed
  · exact Or.inl (congrArg Subtype.val (r.portEquiv.injective same))
  · exact Or.inr ((fixed_piece_port_mem_iff r removed survivor p).mp fixed)

private theorem raw_afterfix_map
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (last : ComponentRestrictionPort source components)
    (lastOwner : source.incidence.portAtom last.1 = survivor.1)
    (after : source.incidence.IsThirtyThreeAAfterFixing
      Finset.univ removed.1 survivor.1 last.1) :
    target.incidence.IsThirtyThreeAAfterFixing Finset.univ
      (r.atomEquiv removed) (r.atomEquiv survivor) (r.portEquiv last) := by
  obtain ⟨degree, notFixed, allC, allO⟩ := after
  refine ⟨(r.p1217_erase_singleton_pieceDegree removed survivor).trans degree, ?_, ?_, ?_⟩
  · intro fixed
    exact notFixed
      ((r.p1217_erase_singleton_piecePortForm removed survivor last lastOwner).symm.trans fixed)
  · intro kind
    have sourceKind := (r.atomKind_map survivor).symm.trans kind
    rcases allC sourceKind with allTop | allBottom
    · left
      intro p member
      let original := r.portEquiv.symm p
      have mappedMember : r.portEquiv original ∈ insert (r.portEquiv last)
          (target.incidence.fixedPiecePortsAt
            (Finset.univ.erase (r.atomEquiv removed))
            {r.atomEquiv survivor} (r.atomEquiv survivor)) := by
        simpa only [original, Equiv.apply_symm_apply] using member
      have sourceMember := inserted_fixed_member_reflect r removed survivor last original
        mappedMember
      have sideRead : target.incidence.portSide p = source.incidence.portSide original.1 := by
        simpa only [original, Equiv.apply_symm_apply] using r.portSide_map original
      exact sideRead.trans (allTop _ sourceMember)
    · right
      intro p member
      let original := r.portEquiv.symm p
      have mappedMember : r.portEquiv original ∈ insert (r.portEquiv last)
          (target.incidence.fixedPiecePortsAt
            (Finset.univ.erase (r.atomEquiv removed))
            {r.atomEquiv survivor} (r.atomEquiv survivor)) := by
        simpa only [original, Equiv.apply_symm_apply] using member
      have sourceMember := inserted_fixed_member_reflect r removed survivor last original
        mappedMember
      have sideRead : target.incidence.portSide p = source.incidence.portSide original.1 := by
        simpa only [original, Equiv.apply_symm_apply] using r.portSide_map original
      exact sideRead.trans (allBottom _ sourceMember)
  · intro kind p member q member' different serial
    have sourceKind := (r.atomKind_map survivor).symm.trans kind
    let originalP := r.portEquiv.symm p
    let originalQ := r.portEquiv.symm q
    have mappedMember : r.portEquiv originalP ∈ insert (r.portEquiv last)
        (target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed))
          {r.atomEquiv survivor} (r.atomEquiv survivor)) := by
      simpa only [originalP, Equiv.apply_symm_apply] using member
    have mappedMember' : r.portEquiv originalQ ∈ insert (r.portEquiv last)
        (target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed))
          {r.atomEquiv survivor} (r.atomEquiv survivor)) := by
      simpa only [originalQ, Equiv.apply_symm_apply] using member'
    have sourceDifferent : originalP.1 ≠ originalQ.1 := by
      intro same
      exact different (r.portEquiv.symm.injective (Subtype.ext same))
    have sourceSerial : source.incidence.SerialPortsAt originalP.1 originalQ.1 :=
      (serial_ports_iff r originalP originalQ).mp
        (by simpa only [originalP, originalQ, Equiv.apply_symm_apply] using serial)
    exact allO sourceKind originalP.1
      (inserted_fixed_member_reflect r removed survivor last originalP mappedMember)
      originalQ.1
      (inserted_fixed_member_reflect r removed survivor last originalQ mappedMember')
      sourceDifferent sourceSerial

end RestrictionReaders

/-! ## The bridge -/

/-- **Produce the ORIGINAL canonical pair of a weak-good `{44}`, without
regularity.** All native geometry is derived from the actual whole `{44}`,
the two restored free ports and the raw Definition 9.4 afterfix reading of
either orientation. The supplied original bond is retained literally; the
native pair has seven edges and that bond is its only bond. -/
theorem actual_pair_restriction_bridge_regularityFree
    (source : MoleculeData) (wf : source.WellFormed)
    (shape : source.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : source.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset source.incidence.Atom) = Finset.univ)
    (first last : source.incidence.Port)
    (firstOwner : source.incidence.portAtom first = F)
    (lastOwner : source.incidence.portAtom last = G)
    (firstFree : (source.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (source.incidence.pairPiece F G).IsFreePort last)
    (after : source.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      source.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first)
    (bond : source.incidence.Edge) (bondForm : source.incidence.edgeForm bond = .bond) :
    let component := source.incidence.moleculeComponentOfEdge bond
    let target := componentRestrictionData source wf {component}
    let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
    ∃ (nativeF nativeG : target.incidence.Atom)
      (nativeFirst nativeLast : target.incidence.Port) (nativeBond : target.incidence.Edge),
      (r.atomEquiv.symm nativeF).1 = F ∧ (r.atomEquiv.symm nativeG).1 = G ∧
      (r.portEquiv.symm nativeFirst).1 = first ∧ (r.portEquiv.symm nativeLast).1 = last ∧
      (r.edgeEquiv.symm nativeBond).1 = bond ∧
      nativeF ≠ nativeG ∧ ({nativeF, nativeG} : Finset target.incidence.Atom) = Finset.univ ∧
      target.incidence.portAtom nativeFirst = nativeF ∧
      target.incidence.portAtom nativeLast = nativeG ∧
      target.incidence.edgeForm (target.incidence.portEdge nativeFirst) = .nonemptyEnd .free ∧
      target.incidence.edgeForm (target.incidence.portEdge nativeLast) = .nonemptyEnd .free ∧
      target.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
      target.incidence.edgeCount = 7 ∧
      (target.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeF nativeG nativeLast ∨
        target.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeG nativeF nativeFirst) ∧
      target.incidence.edgeForm nativeBond = .bond ∧
      ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = nativeBond := by
  intro component target r
  let retainedBond : ComponentRestrictionEdge source {component} := ⟨bond, by
    rw [source.mem_edgesInMoleculeComponents_iff]
    change source.incidence.moleculeComponentOfEdge bond ∈ {component}
    exact Finset.mem_singleton.mpr rfl⟩
  have direction := pair_parentVia source wf F G wholePair bond bondForm
  have firstMember : F ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond F .bottom forward.2.1).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond F .top backward.2.2).2
  have lastMember : G ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond G .top forward.2.2).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond G .bottom backward.2.1).2
  let retainedF : ComponentRestrictionAtom source {component} := ⟨F, firstMember⟩
  let retainedG : ComponentRestrictionAtom source {component} := ⟨G, lastMember⟩
  let retainedFirst :=
    ComponentRestrictionConstruction.portAtRetainedAtom {component} retainedF first firstOwner
  let retainedLast :=
    ComponentRestrictionConstruction.portAtRetainedAtom {component} retainedG last lastOwner
  let nativeF := r.atomEquiv retainedF
  let nativeG := r.atomEquiv retainedG
  let nativeFirst := r.portEquiv retainedFirst
  let nativeLast := r.portEquiv retainedLast
  let nativeBond := r.edgeEquiv retainedBond
  have nativeDifferent : nativeF ≠ nativeG := by
    intro same
    exact different (congrArg Subtype.val (r.atomEquiv.injective same))
  have nativePair : ({nativeF, nativeG} : Finset target.incidence.Atom) = Finset.univ :=
    whole_pair_map r retainedF retainedG wholePair
  have nativeFirstOwner : target.incidence.portAtom nativeFirst = nativeF :=
    (port_owner_iff r retainedFirst retainedF).mpr firstOwner
  have nativeLastOwner : target.incidence.portAtom nativeLast = nativeG :=
    (port_owner_iff r retainedLast retainedG).mpr lastOwner
  have nativeBondBetween : target.incidence.PieceBondBetween Finset.univ Finset.univ
      nativeF nativeG := by
    rcases direction with forward | backward
    · exact whole_bond_of_parentVia target.incidence nativeBond nativeF nativeG
        ((r.parentVia_iff retainedBond retainedF retainedG).mpr forward)
    · obtain ⟨p, q, secondOwner, firstOwner', secondBond, firstBond, seesFirst, seesSecond⟩ :=
        whole_bond_of_parentVia target.incidence nativeBond nativeG nativeF
          ((r.parentVia_iff retainedBond retainedG retainedF).mpr backward)
      exact ⟨q, p, firstOwner', secondOwner, firstBond, secondBond, seesSecond, seesFirst⟩
  have nativeShape : target.incidence.PieceIsFortyFour Finset.univ Finset.univ :=
    ⟨nativeF, nativeG, nativeDifferent, nativePair.symm, nativeBondBetween,
      (whole_piece_degree_map r retainedF).trans (whole_four_degree source.incidence shape F),
      (whole_piece_degree_map r retainedG).trans (whole_four_degree source.incidence shape G)⟩
  have sourceFull : source.incidence.IsFull := ActualFortyFourFixedCarriers.full_of_whole_shape
    source.incidence wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape
  have sourceRegular : source.incidence.IsRegular := source.incidence.isRegular_of_isFull sourceFull
  have sourceFirstFree :
      source.incidence.edgeForm (source.incidence.portEdge first) = .nonemptyEnd .free :=
    (whole_pair_portForm source.incidence wf.linePathWellFormed wf.parentAcyclic sourceRegular
      F G wholePair first).symm.trans firstFree.2
  have sourceLastFree :
      source.incidence.edgeForm (source.incidence.portEdge last) = .nonemptyEnd .free :=
    (whole_pair_portForm source.incidence wf.linePathWellFormed wf.parentAcyclic sourceRegular
      F G wholePair last).symm.trans lastFree.2
  have exhaustive (atom : source.incidence.Atom) : atom = F ∨ atom = G := by
    have member : atom ∈ ({F, G} : Finset source.incidence.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have sourceUnique : ∀ edge : source.incidence.Edge,
      source.incidence.edgeForm edge = .bond → edge = bond := by
    rcases after with forward | backward
    · exact bond_unique_of_fortyFour_cut source.incidence wf.linePathWellFormed wf.parentAcyclic
        sourceRegular F G different exhaustive (whole_four_degree source.incidence shape G)
        forward.1 bond bondForm
    · exact bond_unique_of_fortyFour_cut source.incidence wf.linePathWellFormed wf.parentAcyclic
        sourceRegular G F different.symm (fun atom => (exhaustive atom).symm)
        (whole_four_degree source.incidence shape F) backward.1 bond bondForm
  have nativeAfter :
      target.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeF nativeG nativeLast ∨
        target.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeG nativeF nativeFirst := by
    rcases after with forward | backward
    · exact Or.inl (raw_afterfix_map r retainedF retainedG retainedLast lastOwner forward)
    · exact Or.inr (raw_afterfix_map r retainedG retainedF retainedFirst firstOwner backward)
  have nativeBondForm : target.incidence.edgeForm nativeBond = .bond :=
    (r.edgeForm_map retainedBond).trans bondForm
  have nativeUnique (edge : target.incidence.Edge)
      (form : target.incidence.edgeForm edge = .bond) : edge = nativeBond := by
    let original := r.edgeEquiv.symm edge
    have originalForm : source.incidence.edgeForm original.1 = .bond := by
      have mapped : target.incidence.edgeForm (r.edgeEquiv original) = .bond := by
        simpa only [original, Equiv.apply_symm_apply] using form
      exact (r.edgeForm_map original).symm.trans mapped
    have same : original = retainedBond := Subtype.ext (sourceUnique original.1 originalForm)
    exact (r.edgeEquiv.apply_symm_apply edge).symm.trans (congrArg r.edgeEquiv same)
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    refine ⟨F, (source.incidence.mem_moleculeComponentAtoms component F).mpr ?_⟩
    rcases direction with forward | backward
    · exact ⟨bond, .bottom, rfl, forward.2.1⟩
    · exact ⟨bond, .top, rfl, backward.2.2⟩
  have noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd :=
    AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge source wf component hasAtom
  have targetWF : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf {component}
  have nativeExhaustive : ∀ atom : target.incidence.Atom, atom = nativeF ∨ atom = nativeG := by
    intro atom
    have member : atom ∈ ({nativeF, nativeG} : Finset target.incidence.Atom) := by
      rw [nativePair]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have seven : target.incidence.edgeCount = 7 :=
    edgeCount_eq_seven_of_two_atoms_unique_bond target.incidence targetWF.linePathWellFormed
      targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts nativeF nativeG
      nativeDifferent nativeExhaustive nativeBond nativeBondForm nativeUnique noEmpty
  have nativeActualFirst : target.incidence.edgeForm (target.incidence.portEdge nativeFirst) =
      .nonemptyEnd .free := by
    change target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv retainedFirst)) = _
    rw [r.portEdge_map, r.edgeForm_map]
    exact sourceFirstFree
  have nativeActualLast : target.incidence.edgeForm (target.incidence.portEdge nativeLast) =
      .nonemptyEnd .free := by
    change target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv retainedLast)) = _
    rw [r.portEdge_map, r.edgeForm_map]
    exact sourceLastFree
  refine ⟨nativeF, nativeG, nativeFirst, nativeLast, nativeBond, ?_, ?_, ?_, ?_, ?_,
    nativeDifferent, nativePair, nativeFirstOwner, nativeLastOwner,
    nativeActualFirst, nativeActualLast, nativeShape, seven,
    nativeAfter, nativeBondForm, nativeUnique⟩
  · exact congrArg Subtype.val (r.atomEquiv.symm_apply_apply retainedF)
  · exact congrArg Subtype.val (r.atomEquiv.symm_apply_apply retainedG)
  · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply retainedFirst)
  · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply retainedLast)
  · exact congrArg Subtype.val (r.edgeEquiv.symm_apply_apply retainedBond)

end

end Boltzmann.Estimates.ActualPairRestrictionBridgeRegularityFree
