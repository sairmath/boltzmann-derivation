module

public import Boltzmann.Estimates.Prop1217ActualWholePairMarkedShape
public import Boltzmann.Molecule.Prop1217ActualPairComponentSeven
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAUniqueBond

/-!
# The literal original pair required by the SAME-Q strong-close consumer

Restrict the original whole {44} source to the complete component of an
actual original bond. Both restored ports keep their exact source decoders.
The original whole {44} witness produces the native whole {44} predicate;
the real regular-after-fixing and auxiliary raw-afterfix conditions transport
to that unchanged native pair. The established actual marking theorem is
then applied to the native pair itself.

The marked original source and its canonical singleton restriction supply
seven edges. Complete-component edge naming is independent of end status,
so this is the edge count of the ORIGINAL unmarked native pair as well.
The marked original unique-bond theorem identifies the same original bond,
which the native edge decoder retains literally.

No complete marked/unmarked MoleculeData equality, target shape, target
regularity, seven-edge, unique-bond or integral-success premise is supplied.
Empty source spectators are retained outside this one complete component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualPairRestrictionMarkedBridge

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere Boltzmann.Molecule.FixedEndMarkMoleculeData

noncomputable section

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
      ⟨owner, (r.p1217_erase_singleton_piecePortForm removed survivor p owner).symm.trans nativeFixed⟩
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
      have sourceMember := inserted_fixed_member_reflect r removed survivor last original mappedMember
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
      have sourceMember := inserted_fixed_member_reflect r removed survivor last original mappedMember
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

private theorem pair_portForm_map
    (r : ComponentRestrictionRealization source target components)
    (F G : ComponentRestrictionAtom source components)
    (sourceRegular : source.incidence.IsRegular) (targetRegular : target.incidence.IsRegular)
    (wholePair : ({F.1, G.1} : Finset source.incidence.Atom) = Finset.univ)
    (nativePair : ({r.atomEquiv F, r.atomEquiv G} : Finset target.incidence.Atom) = Finset.univ)
    (p : ComponentRestrictionPort source components) :
    (target.incidence.pairPiece (r.atomEquiv F) (r.atomEquiv G)).portForm (r.portEquiv p) =
      (source.incidence.pairPiece F.1 G.1).portForm p.1 := by
  calc
    _ = target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv p)) :=
      whole_pair_portForm target.incidence r.targetWellFormed.linePathWellFormed
        r.targetWellFormed.parentAcyclic targetRegular _ _ nativePair _
    _ = source.incidence.edgeForm (source.incidence.portEdge p.1) := by
      rw [r.portEdge_map, r.edgeForm_map]
      rfl
    _ = _ := (whole_pair_portForm source.incidence r.sourceWellFormed.linePathWellFormed
      r.sourceWellFormed.parentAcyclic sourceRegular _ _ wholePair _).symm

private theorem regular_afterfix_map
    (r : ComponentRestrictionRealization source target components)
    (F G : ComponentRestrictionAtom source components)
    (sourceRegular : source.incidence.IsRegular) (targetRegular : target.incidence.IsRegular)
    (wholePair : ({F.1, G.1} : Finset source.incidence.Atom) = Finset.univ)
    (nativePair : ({r.atomEquiv F, r.atomEquiv G} : Finset target.incidence.Atom) = Finset.univ)
    (p : ComponentRestrictionPort source components)
    (regular : (source.incidence.pairPiece F.1 G.1).RegularAfterFixing p.1) :
    (target.incidence.pairPiece (r.atomEquiv F) (r.atomEquiv G)).RegularAfterFixing
      (r.portEquiv p) := by
  intro kind q serial
  have kindRead : target.incidence.atomKind (target.incidence.portAtom (r.portEquiv p)) =
      source.incidence.atomKind (source.incidence.portAtom p.1) := by
    rw [r.portAtom_map, r.atomKind_map]
    rfl
  have sourceKind := kindRead.symm.trans kind
  let original := r.portEquiv.symm q
  have sourceSerial : source.incidence.SerialPortsAt p.1 original.1 :=
    (serial_ports_iff r p original).mp
      (by simpa only [original, Equiv.apply_symm_apply] using serial)
  have sourceFree := regular sourceKind original.1 sourceSerial
  have nativeFree := (pair_portForm_map r F G sourceRegular targetRegular
    wholePair nativePair original).trans sourceFree
  simpa only [original, Equiv.apply_symm_apply] using nativeFree

end RestrictionReaders

private theorem marked_bond_iff
    (M : RawIncidence) (first last : M.Port)
    (firstFree : M.edgeForm (M.portEdge first) = .nonemptyEnd .free)
    (lastFree : M.edgeForm (M.portEdge last) = .nonemptyEnd .free)
    (edge : M.Edge) :
    (M.withFixedEndMarks {M.portEdge first, M.portEdge last}).edgeForm edge = .bond ↔
      M.edgeForm edge = .bond := by
  by_cases member : edge ∈ ({M.portEdge first, M.portEdge last} : Finset M.Edge)
  · have free : M.edgeForm edge = .nonemptyEnd .free := by
      rcases Finset.mem_insert.mp member with firstEq | lastMember
      · exact firstEq.symm ▸ firstFree
      · exact (Finset.mem_singleton.mp lastMember).symm ▸ lastFree
    simp only [RawIncidence.withFixedEndMarks, ite_eq_left member, free, reduceCtorEq]
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_right member]

/-- Produce the ORIGINAL canonical pair and its exact selected-end marking
for the SAME-Q strong-close backend. All successful native geometry is
derived from actual whole-{44}, restored-free, regular-after-fixing and raw
auxiliary-afterfix inputs. The supplied original bond is retained literally. -/
theorem q1217_actual_pair_restriction_marked_bridge
    (source : MoleculeData) (wf : source.WellFormed)
    (shape : source.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : source.incidence.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset source.incidence.Atom) = Finset.univ)
    (first last : source.incidence.Port)
    (firstOwner : source.incidence.portAtom first = F)
    (lastOwner : source.incidence.portAtom last = G)
    (firstFree : (source.incidence.pairPiece F G).IsFreePort first)
    (lastFree : (source.incidence.pairPiece F G).IsFreePort last)
    (firstRegular : (source.incidence.pairPiece F G).RegularAfterFixing first)
    (lastRegular : (source.incidence.pairPiece F G).RegularAfterFixing last)
    (after : source.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last)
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
      (target.incidence.withFixedEndMarks
        {target.incidence.portEdge nativeFirst, target.incidence.portEdge nativeLast}).IsRegular ∧
      (target.incidence.withFixedEndMarks
        {target.incidence.portEdge nativeFirst, target.incidence.portEdge nativeLast}).PieceIsThirtyThreeA
          Finset.univ Finset.univ ∧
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
  have nativeRegular : target.incidence.IsRegular := r.p1217_componentRestriction_isRegular sourceRegular
  have sourceFirstFree : source.incidence.edgeForm (source.incidence.portEdge first) = .nonemptyEnd .free :=
    (whole_pair_portForm source.incidence wf.linePathWellFormed wf.parentAcyclic sourceRegular
      F G wholePair first).symm.trans firstFree.2
  have sourceLastFree : source.incidence.edgeForm (source.incidence.portEdge last) = .nonemptyEnd .free :=
    (whole_pair_portForm source.incidence wf.linePathWellFormed wf.parentAcyclic sourceRegular
      F G wholePair last).symm.trans lastFree.2
  have nativeFirstFree : (target.incidence.pairPiece nativeF nativeG).IsFreePort nativeFirst := by
    refine ⟨?_, (pair_portForm_map r retainedF retainedG sourceRegular nativeRegular
      wholePair nativePair retainedFirst).trans firstFree.2⟩
    change target.incidence.portAtom nativeFirst ∈ ({nativeF, nativeG} : Finset target.incidence.Atom)
    rw [nativePair]
    exact Finset.mem_univ _
  have nativeLastFree : (target.incidence.pairPiece nativeF nativeG).IsFreePort nativeLast := by
    refine ⟨?_, (pair_portForm_map r retainedF retainedG sourceRegular nativeRegular
      wholePair nativePair retainedLast).trans lastFree.2⟩
    change target.incidence.portAtom nativeLast ∈ ({nativeF, nativeG} : Finset target.incidence.Atom)
    rw [nativePair]
    exact Finset.mem_univ _
  have nativeFirstRegular :
      (target.incidence.pairPiece nativeF nativeG).RegularAfterFixing nativeFirst :=
    regular_afterfix_map r retainedF retainedG sourceRegular nativeRegular
      wholePair nativePair retainedFirst firstRegular
  have nativeLastRegular :
      (target.incidence.pairPiece nativeF nativeG).RegularAfterFixing nativeLast :=
    regular_afterfix_map r retainedF retainedG sourceRegular nativeRegular
      wholePair nativePair retainedLast lastRegular
  have nativeAfter : target.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeF nativeG nativeLast :=
    raw_afterfix_map r retainedF retainedG retainedLast lastOwner after
  have nativeMarkedRegular : (target.incidence.withFixedEndMarks
      {target.incidence.portEdge nativeFirst, target.incidence.portEdge nativeLast}).IsRegular :=
    q1217_actual_whole_pair_marked_isRegular target.incidence r.targetWellFormed.linePathWellFormed
      r.targetWellFormed.parentAcyclic r.targetWellFormed.atomsHaveTwoTopPorts
      r.targetWellFormed.atomsHaveTwoBottomPorts nativeShape nativeF nativeG nativeDifferent nativePair
      nativeFirst nativeLast nativeFirstOwner nativeLastOwner nativeFirstFree nativeLastFree
      nativeFirstRegular nativeLastRegular
  have nativeMarkedShape : (target.incidence.withFixedEndMarks
      {target.incidence.portEdge nativeFirst, target.incidence.portEdge nativeLast}).PieceIsThirtyThreeA
        Finset.univ Finset.univ :=
    q1217_actual_whole_pair_marked_isThirtyThreeA target.incidence r.targetWellFormed.linePathWellFormed
      r.targetWellFormed.parentAcyclic r.targetWellFormed.atomsHaveTwoTopPorts
      r.targetWellFormed.atomsHaveTwoBottomPorts nativeShape nativeF nativeG nativeDifferent nativePair
      nativeFirst nativeLast nativeFirstOwner nativeLastOwner nativeFirstFree nativeLastFree
      nativeLastRegular nativeAfter
  let marks : Finset source.incidence.Edge := {source.incidence.portEdge first, source.incidence.portEdge last}
  have freeMarks : ∀ edge ∈ marks, source.incidence.edgeForm edge = .nonemptyEnd .free := by
    intro edge member
    rcases Finset.mem_insert.mp member with firstEq | lastMember
    · exact firstEq.symm ▸ sourceFirstFree
    · exact (Finset.mem_singleton.mp lastMember).symm ▸ sourceLastFree
  let marked := markedData source marks freeMarks
  have markedWF : marked.WellFormed := markedData_wellFormed source marks freeMarks wf
  have markedRegular : marked.incidence.IsRegular :=
    q1217_actual_whole_pair_marked_isRegular source.incidence wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape F G different wholePair
      first last firstOwner lastOwner firstFree lastFree firstRegular lastRegular
  have markedShape : marked.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ :=
    q1217_actual_whole_pair_marked_isThirtyThreeA source.incidence wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape F G different wholePair
      first last firstOwner lastOwner firstFree lastFree lastRegular after
  have markedBond : marked.incidence.edgeForm bond = .bond :=
    (marked_bond_iff source.incidence first last sourceFirstFree sourceLastFree bond).mpr bondForm
  have markedSeven :=
    (p1217_actual_pair_component_seven marked markedWF markedRegular markedShape bond markedBond).2.2
  have seven : target.incidence.edgeCount = 7 := by
    change target.incidence.edgeCount = 7 at markedSeven
    exact markedSeven
  obtain ⟨_unique, _uniqueForm, onlyMarked⟩ :=
    OriginalThirtyThreeAUniqueBond.existsUnique_original_bond marked.incidence
      markedWF.linePathWellFormed markedWF.parentAcyclic markedRegular markedShape
  have sourceUnique (edge : source.incidence.Edge)
      (form : source.incidence.edgeForm edge = .bond) : edge = bond := by
    have markedForm : marked.incidence.edgeForm edge = .bond :=
      (marked_bond_iff source.incidence first last sourceFirstFree sourceLastFree edge).mpr form
    exact (onlyMarked edge markedForm).trans (onlyMarked bond markedBond).symm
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
    nativeMarkedRegular, nativeMarkedShape, nativeBondForm, nativeUnique⟩
  · exact congrArg Subtype.val (r.atomEquiv.symm_apply_apply retainedF)
  · exact congrArg Subtype.val (r.atomEquiv.symm_apply_apply retainedG)
  · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply retainedFirst)
  · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply retainedLast)
  · exact congrArg Subtype.val (r.edgeEquiv.symm_apply_apply retainedBond)

end

end Boltzmann.Estimates.ActualPairRestrictionMarkedBridge
