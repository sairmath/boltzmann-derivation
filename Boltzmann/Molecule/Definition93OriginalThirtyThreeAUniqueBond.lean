module

public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates

/-!
# The unique original bond of a whole {33A} molecule



Locked arXiv:2408.07818v3, Definition 8.11 and Figure 15, printed71,
and Proposition9.3(1), complete printed78--79. The actual auxiliary cut
in the whole {33A} predicate lowers the surviving atom's degree from three
to two. The exact cutting degree law therefore gives one newly fixed port.

Every original bond joins the two actual atoms. Native parent acyclicity
orients all such bonds in the same direction. At a C-atom, or on the bottom
side of an O-atom, its surviving port is newly fixed. On the top side of
an O-atom, its literal serial bottom partner is newly fixed instead; the
existing exact serial-partner equivalence is injective. Thus distinct
original bond labels cannot share the sole newly fixed port.

No seven-edge count, absence of isolated empty edges, NoTwoOvSegments,
fixed-carrier classification, source identity or analytic bound is assumed.
Separate atom-port arities are unnecessary because the actual shape gives
the two degrees used here. Empty edges remain wholly unrestricted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeAUniqueBond

open Classical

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

/-- An actual whole {33A} regular molecule has exactly one original bond.
The statement permits any number of isolated empty edges; no edge count or
additional maximal-segment uniqueness assumption is used. -/
theorem existsUnique_original_bond
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    ∃! bond : M.Edge, M.edgeForm bond = .bond := by
  obtain ⟨removed, survivor, different, allAtoms, two⟩ := shape.2
  have exhaustive : ∀ atom : M.Atom, atom = removed ∨ atom = survivor := by
    intro atom
    have member : atom ∈ ({removed, survivor} : Finset M.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  obtain ⟨first, second, _, firstPair, connected, firstDegree, secondDegree⟩ := shape.1
  have survivorDegree : M.degreeIn Finset.univ survivor = 3 := by
    have member : survivor ∈ ({first, second} : Finset M.Atom) := by
      rw [← firstPair]
      exact Finset.mem_univ survivor
    rcases (Finset.mem_insert.mp member) with equal | member
    · exact (whole_pieceDegree_eq_degreeIn M survivor).symm.trans
        (by rw [equal]; exact firstDegree)
    · have equal := Finset.mem_singleton.mp member
      exact (whole_pieceDegree_eq_degreeIn M survivor).symm.trans
        (by rw [equal]; exact secondDegree)
  have cutDegree : M.degreeIn (Finset.univ.erase removed) survivor = 2 :=
    (M.pieceDegree_singleton hpath regular _ survivor).symm.trans two.1
  have survivorRemains : survivor ∈ (Finset.univ.erase removed : Finset M.Atom) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact different.symm
  have one : (M.newlyFixedPortsAt Finset.univ (Finset.univ.erase removed) survivor).card = 1 := by
    have degreeLaw := M.degreeIn_add_card_newlyFixedPortsAt hpath regular
      (Finset.erase_subset removed Finset.univ) survivorRemains
    omega
  obtain ⟨p, _, _, _, pieceBond, _, _, _⟩ := connected
  have originalBond : M.edgeForm (M.portEdge p) = .bond :=
    (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).symm.trans
      pieceBond
  refine ⟨M.portEdge p, originalBond, ?_⟩
  intro edge bond
  have sameDirectionEqual : ∀ (side : Side),
      M.EdgeAtAtomOnSide survivor side edge →
      M.EdgeAtAtomOnSide survivor side (M.portEdge p) →
      removed ∈ M.segmentAtoms edge →
      removed ∈ M.segmentAtoms (M.portEdge p) → edge = M.portEdge p := by
    intro side edgeIncidence originalIncidence edgeRemoved originalRemoved
    obtain ⟨q, qAtom, qSide, qEdge⟩ :=
      (M.edgeAtAtomOnSide_iff survivor side edge).mp edgeIncidence
    obtain ⟨r, rAtom, rSide, rEdge⟩ :=
      (M.edgeAtAtomOnSide_iff survivor side (M.portEdge p)).mp originalIncidence
    have equal := ports_eq_of_one_newlyFixed M hpath regular removed survivor different
      one q r qAtom rAtom (qSide.trans rSide.symm)
      (by simpa only [qEdge] using edgeRemoved)
      (by simpa only [rEdge] using originalRemoved)
    exact qEdge.symm.trans ((congrArg M.portEdge equal).trans rEdge)
  have removedMember : ∀ (edge : M.Edge) (side : Side),
      M.EdgeAtAtomOnSide removed side edge → removed ∈ M.segmentAtoms edge := by
    intro edge side incidence
    obtain ⟨q, qAtom, _, qEdge⟩ := (M.edgeAtAtomOnSide_iff removed side edge).mp incidence
    simpa only [qAtom, qEdge] using M.portAtom_mem_segmentAtoms q
  rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
      edge bond with edgeForward | edgeBackward
  · rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
        (M.portEdge p) originalBond with originalForward | originalBackward
    · exact sameDirectionEqual .top edgeForward.2.2 originalForward.2.2
        (removedMember _ .bottom edgeForward.2.1)
        (removedMember _ .bottom originalForward.2.1)
    · exact False.elim (hacyclic.precedes_asymm
        (M.precedes_of_parent ⟨edge, edgeForward⟩)
        (M.precedes_of_parent ⟨M.portEdge p, originalBackward⟩))
  · rcases oriented_between_only_atoms M hpath hacyclic removed survivor exhaustive
        (M.portEdge p) originalBond with originalForward | originalBackward
    · exact False.elim (hacyclic.precedes_asymm
        (M.precedes_of_parent ⟨edge, edgeBackward⟩)
        (M.precedes_of_parent ⟨M.portEdge p, originalForward⟩))
    · exact sameDirectionEqual .bottom edgeBackward.2.1 originalBackward.2.1
        (removedMember _ .top edgeBackward.2.2)
        (removedMember _ .top originalBackward.2.2)

end Boltzmann.Molecule.OriginalThirtyThreeAUniqueBond
