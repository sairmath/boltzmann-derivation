module

public import Boltzmann.Molecule.Prop1217ComponentRestrictionRegular
public import Boltzmann.Molecule.Prop1217ComponentRestrictionSingletonPieceForms
public import Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount

/-!
# Seven edges in the actual complete component of a native whole {33A} pair

The original whole {33A} witness supplies the actual exhaustive pair of
atoms and its actual auxiliary erased-singleton {2} cut. The endpoints of
the supplied original bond are distinct by original parent acyclicity,
so its complete component retains both atoms and every port at them.

The canonical restriction transports the original degrees through the
complete port fibers and transports the same original ParentVia bond.
The erased-singleton {2} predicate is transported by the existing actual
singleton-piece theorem. Original regularity transports to the native
target by complete-component incidence. The established canonical {33A}
edge-count theorem then proves seven edges, deriving absence of empty
edges and the unique bond inside that target.

No target shape, target regularity, seven-edge count, no-empty carrier or
successful cutting run is supplied. All other original components,
including empty spectators, remain in the source. This is a structural
component result; it constructs no new source integral or gain estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

private theorem actual_pair_parentVia
    (source : MoleculeData) (wf : source.WellFormed)
    (first second : source.incidence.Atom)
    (allAtoms : (Finset.univ : Finset source.incidence.Atom) = {first, second})
    (bond : source.incidence.Edge)
    (bondForm : source.incidence.edgeForm bond = .bond) :
    source.incidence.ParentVia bond first second ∨
      source.incidence.ParentVia bond second first := by
  classical
  let certified : source.incidence.BondEdge := ⟨bond, bondForm⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive : ∀ atom : source.incidence.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset source.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact False.elim (different (parent.trans child.symm))
    · exact Or.inl (by simpa only [parent, child] using endpoints)
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact Or.inr (by simpa only [parent, child] using endpoints)
    · exact False.elim (different (parent.trans child.symm))

private theorem whole_pair_map
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (first second : ComponentRestrictionAtom source components)
    (allAtoms : (Finset.univ : Finset source.incidence.Atom) = {first.1, second.1}) :
    (Finset.univ : Finset target.incidence.Atom) =
      {r.atomEquiv first, r.atomEquiv second} := by
  classical
  ext atom
  constructor
  · intro _
    let original := r.atomEquiv.symm atom
    have member : original.1 ∈ ({first.1, second.1} : Finset source.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ _
    rcases Finset.mem_insert.mp member with firstMember | secondMember
    · apply Finset.mem_insert.mpr
      left
      have same : original = first := Subtype.ext firstMember
      exact (r.atomEquiv.apply_symm_apply atom).symm.trans (congrArg r.atomEquiv same)
    · apply Finset.mem_insert.mpr
      right
      apply Finset.mem_singleton.mpr
      have same : original = second := Subtype.ext (Finset.mem_singleton.mp secondMember)
      exact (r.atomEquiv.apply_symm_apply atom).symm.trans (congrArg r.atomEquiv same)
  · intro _
    exact Finset.mem_univ _

private theorem whole_port_owner_iff
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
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
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components) :
    target.incidence.piecePortForm Finset.univ Finset.univ (r.portEquiv p) =
      source.incidence.piecePortForm Finset.univ Finset.univ p.1 := by
  calc
    target.incidence.piecePortForm Finset.univ Finset.univ (r.portEquiv p) =
        target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv p)) :=
      target.incidence.piecePortForm_of_inside
        (target.incidence.segmentIntact_univ _) (target.incidence.segmentIntact_univ _)
    _ = source.incidence.edgeForm (source.incidence.portEdge p.1) := by
      rw [r.portEdge_map, r.edgeForm_map]
      rfl
    _ = source.incidence.piecePortForm Finset.univ Finset.univ p.1 :=
      (source.incidence.piecePortForm_of_inside
        (source.incidence.segmentIntact_univ _) (source.incidence.segmentIntact_univ _)).symm

private theorem whole_piece_degree_map
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.pieceDegree Finset.univ Finset.univ (r.atomEquiv a) =
      source.incidence.pieceDegree Finset.univ Finset.univ a.1 := by
  classical
  unfold RawIncidence.pieceDegree
  apply Finset.card_bij (fun q _ => (r.portEquiv.symm q).1)
  · intro q member
    obtain ⟨nativeOwner, nativeNonFixed⟩ :=
      (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := r.portEquiv.symm q
    have mappedOwner : target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a := by
      simpa only [p, Equiv.apply_symm_apply] using nativeOwner
    have owner := (whole_port_owner_iff r p a).mp mappedOwner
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
        ⟨(whole_port_owner_iff r p a).mpr owner, ?_⟩
      intro fixed
      exact nonFixed ((whole_piece_portForm_map r p).symm.trans fixed)
    · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply p)

private theorem whole_bond_of_parentVia
    (M : RawIncidence) (bond : M.Edge) (parent child : M.Atom)
    (incidence : M.ParentVia bond parent child) :
    M.PieceBondBetween Finset.univ Finset.univ parent child := by
  classical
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

/-- The canonical restriction to the complete component of an actual
original bond is regular, whole {33A}, and has seven edges. All three
conclusions are derived from the unchanged native original {33A} witness. -/
theorem p1217_actual_pair_component_seven
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular)
    (shape : source.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (bond : source.incidence.Edge)
    (bondForm : source.incidence.edgeForm bond = .bond) :
    let component := source.incidence.moleculeComponentOfEdge bond
    let target := componentRestrictionData source wf {component}
    target.incidence.IsRegular ∧
      target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      target.incidence.edgeCount = 7 := by
  classical
  intro component target
  let r : ComponentRestrictionRealization source target {component} :=
    ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  let retainedBond : ComponentRestrictionEdge source {component} := ⟨bond, by
    rw [source.mem_edgesInMoleculeComponents_iff]
    change source.incidence.moleculeComponentOfEdge bond ∈ {component}
    exact Finset.mem_singleton.mpr rfl⟩
  obtain ⟨first, second, different, allAtoms, _sourceBond, firstDegree, secondDegree⟩ := shape.1
  have direction := actual_pair_parentVia source wf first second allAtoms bond bondForm
  have firstMember : first ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond first .bottom forward.2.1).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond first .top backward.2.2).2
  have secondMember : second ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond second .top forward.2.2).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond second .bottom backward.2.1).2
  have allRetained : ∀ atom : source.incidence.Atom,
      atom ∈ source.atomsInMoleculeComponents {component} := by
    intro atom
    have member : atom ∈ ({first, second} : Finset source.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    rcases Finset.mem_insert.mp member with same | member
    · exact same.symm ▸ firstMember
    · exact (Finset.mem_singleton.mp member).symm ▸ secondMember
  let firstRetained : ComponentRestrictionAtom source {component} := ⟨first, firstMember⟩
  let secondRetained : ComponentRestrictionAtom source {component} := ⟨second, secondMember⟩
  have nativeDifferent : r.atomEquiv firstRetained ≠ r.atomEquiv secondRetained := by
    intro same
    exact different (congrArg Subtype.val (r.atomEquiv.injective same))
  have nativeAtoms : (Finset.univ : Finset target.incidence.Atom) =
      {r.atomEquiv firstRetained, r.atomEquiv secondRetained} :=
    whole_pair_map r firstRetained secondRetained allAtoms
  have nativeBond : target.incidence.PieceBondBetween Finset.univ Finset.univ
      (r.atomEquiv firstRetained) (r.atomEquiv secondRetained) := by
    rcases direction with forward | backward
    · exact whole_bond_of_parentVia target.incidence (r.edgeEquiv retainedBond)
        (r.atomEquiv firstRetained) (r.atomEquiv secondRetained)
        ((r.parentVia_iff retainedBond firstRetained secondRetained).mpr forward)
    · obtain ⟨p, q, secondOwner, firstOwner, secondBond, firstBond, seesFirst, seesSecond⟩ :=
        whole_bond_of_parentVia target.incidence (r.edgeEquiv retainedBond)
          (r.atomEquiv secondRetained) (r.atomEquiv firstRetained)
          ((r.parentVia_iff retainedBond secondRetained firstRetained).mpr backward)
      exact ⟨q, p, firstOwner, secondOwner, firstBond, secondBond, seesSecond, seesFirst⟩
  have nativeThirtyThree : target.incidence.PieceIsThirtyThree Finset.univ Finset.univ :=
    ⟨r.atomEquiv firstRetained, r.atomEquiv secondRetained, nativeDifferent,
      nativeAtoms, nativeBond, (whole_piece_degree_map r firstRetained).trans firstDegree,
      (whole_piece_degree_map r secondRetained).trans secondDegree⟩
  obtain ⟨removed, survivor, auxiliaryDifferent, auxiliaryAtoms, auxiliaryTwo⟩ := shape.2
  let removedRetained : ComponentRestrictionAtom source {component} :=
    ⟨removed, allRetained removed⟩
  let survivorRetained : ComponentRestrictionAtom source {component} :=
    ⟨survivor, allRetained survivor⟩
  have nativeAuxiliaryDifferent : r.atomEquiv removedRetained ≠ r.atomEquiv survivorRetained := by
    intro same
    exact auxiliaryDifferent (congrArg Subtype.val (r.atomEquiv.injective same))
  have nativeShape : target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ :=
    ⟨nativeThirtyThree, r.atomEquiv removedRetained, r.atomEquiv survivorRetained,
      nativeAuxiliaryDifferent, whole_pair_map r removedRetained survivorRetained auxiliaryAtoms,
      r.p1217_erase_singleton_pieceIsTwoAt removedRetained survivorRetained auxiliaryTwo⟩
  have nativeRegular : target.incidence.IsRegular := r.p1217_componentRestriction_isRegular regular
  have seven : target.incidence.edgeCount = 7 :=
    ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
      source wf component nativeShape nativeRegular
  exact ⟨nativeRegular, nativeShape, seven⟩

end

end Boltzmann.Molecule
