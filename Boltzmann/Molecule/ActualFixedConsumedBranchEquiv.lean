module

public import Boltzmann.Molecule.ActualCutCreatedSimplePair
public import Boltzmann.Molecule.ActualCutNativeCopyFactor
public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.Definition814OriginalChainBranchResidual
public import Boltzmann.Molecule.Definition814ActualStarVectorMeasureGluing

/-!
# Actual fixed-side consumed O branches of one cut

The first exact chart below identifies fixed-side original affected bonds
with the internal omitted O indices of their own original maximal class.
It retains the real output allocation and every inherited/empty coordinate.
The subsequent child-branch geometry uses genuine transported presentation
families, not an alignment input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814FixedConsumedBranchEquiv

open Classical Definition812OrderedCut
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalChainBranchResidual
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualCutCopyStarCoverage ActualInternalCopyRoute ActualCutStarVectorSplit
open ActualCutCreatedSimplePair ActualCreatedFixedOrigin ActualNestedConsumedMask

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The local nonfixed output obtained from an internal omitted O index. -/
private def internalLocal
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    AffectedNonfixedCutEdge hp ha selection edgeClass :=
  orderedOutputNonfixedEquiv
    (affectedSelectedIndices hp ha selection edgeClass)
    (affectedSelectedIndices_nonempty hp ha selection edgeClass)
    (Sum.inr (Sum.inr internal))

/-- The original affected bond represented by that exact local member. -/
private def bondOfInternal
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val) :=
  (affectedBondNonfixedEquiv hp ha selection edgeClass).symm
    (internalLocal data wf selection edgeClass internal)

private theorem bondOfInternal_local
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (affectedBondNonfixedEquiv hp ha selection edgeClass
      (bondOfInternal data wf selection edgeClass internal)).val =
        Sum.inl (Sum.inr (Sum.inr internal)) := by
  unfold bondOfInternal
  rw [Equiv.apply_symm_apply]
  rfl

/-- An internal omitted atom's TOP free end is allocated to the actual fixed
child, because the original atom at that literal port is unselected. -/
private theorem internal_edge_not_free
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    ¬ GeneralCutEdgeFree data wf selection
      (internalFreeEdge data wf selection ⟨edgeClass, internal⟩) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let top := (orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort internal.val internal.property.1)).val
  have ports := internal_pair_original_ports data wf selection edgeClass internal
  intro free
  have chosen := (generalCutEdgeFree_iff_of_port data wf selection
    (internalFreeEdge data wf selection ⟨edgeClass, internal⟩)
    top ports.2.1).mp free
  exact ports.2.2.2.2.2.2 chosen

/-- Converse to `nonfixed_not_free_is_internal`: each internal member is
exactly one original affected bond on the fixed side, not merely an eligible
new copy. -/
private def internalBond
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    BondOnSide data wf selection false edgeClass := by
  let bond := bondOfInternal data wf selection edgeClass internal
  let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond
  let whole := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have source : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond
  have localEq := bondOfInternal_local data wf selection edgeClass internal
  have wholeEq : whole.val = internalFreeEdge data wf selection ⟨edgeClass, internal⟩ := by
    change generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge.val⟩) = _
    rw [localEq]
    rfl
  refine ⟨bond, ?_⟩
  rw [originalStarSide_eq_actual, ← source, Equiv.symm_apply_apply]
  rw [wholeEq]
  exact decide_eq_false (internal_edge_not_free data wf selection edgeClass internal)

private theorem internalBond_local
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (affectedBondNonfixedEquiv hp ha selection edgeClass
      (internalBond data wf selection edgeClass internal).val).val =
        Sum.inl (Sum.inr (Sum.inr internal)) :=
  bondOfInternal_local data wf selection edgeClass internal

/-- The forward fixed-side classification from actual side allocation. -/
private theorem fixedBond_internal_exists
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    ∃ internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass),
      (affectedBondNonfixedEquiv hp ha selection edgeClass bond.val).val =
        Sum.inl (Sum.inr (Sum.inr internal)) := by
  let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond.val
  let whole := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have source : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond.val⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond.val
  have allocation := bond.property
  rw [originalStarSide_eq_actual, ← source, Equiv.symm_apply_apply] at allocation
  have notFree : ¬ GeneralCutEdgeFree data wf selection whole.val :=
    of_decide_eq_false allocation
  exact nonfixed_not_free_is_internal data wf selection edgeClass localEdge notFree

private def internalOfBond
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    InternalUnselected (affectedSelectedIndices hp ha selection edgeClass) :=
  Classical.choose (fixedBond_internal_exists data wf selection edgeClass bond)

private theorem internalOfBond_local
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    (affectedBondNonfixedEquiv hp ha selection edgeClass bond.val).val =
      Sum.inl (Sum.inr (Sum.inr (internalOfBond data wf selection edgeClass bond))) :=
  Classical.choose_spec (fixedBond_internal_exists data wf selection edgeClass bond)

/-- Classwise exact equivalence: fixed-side original bonds are precisely
internal omitted O simple-pair indices.  Inherited fixed ends and empty ends
never enter the domain or codomain. -/
def fixedBondInternalEquiv
    (edgeClass : AffectedOriginalClass hp selection) :
    BondOnSide data wf selection false edgeClass ≃
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass) where
  toFun := internalOfBond data wf selection edgeClass
  invFun := internalBond data wf selection edgeClass
  left_inv := by
    intro bond
    apply Subtype.ext
    apply (affectedBondNonfixedEquiv hp ha selection edgeClass).injective
    apply Subtype.ext
    exact ((internalOfBond_local data wf selection edgeClass bond).trans
      (internalBond_local data wf selection edgeClass
        (internalOfBond data wf selection edgeClass bond)).symm).symm
  right_inv := by
    intro internal
    apply Subtype.ext
    have forward := internalOfBond_local data wf selection edgeClass
      (internalBond data wf selection edgeClass internal)
    rw [internalBond_local] at forward
    have same := Sum.inl.inj forward
    have same := Sum.inr.inj same
    have same := Sum.inr.inj same
    exact congrArg Subtype.val same.symm

/-- The complete fixed-side bond index chart.  Its sigma tag is the actual
affected original maximal class; distinct classes and internal indices stay
distinct. -/
def fixedBondsInternalEquiv :
    (Σ edgeClass : AffectedOriginalClass hp selection,
      BondOnSide data wf selection false edgeClass) ≃
    (Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :=
  Equiv.sigmaCongrRight fun edgeClass =>
    fixedBondInternalEquiv data wf selection edgeClass

/-- The unique internal-index copy canonically attached to this fixed-side
bond; it is chosen from the exact bond/internal equivalence, not from a
same-class existential. -/
def internalCopyForBond
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    AffectedFixedCopy hp ha selection edgeClass :=
  let internal := fixedBondInternalEquiv data wf selection edgeClass bond
  ⟨internal.val, internal.property.2.2⟩

/-- A presentation branch at a given oriented serial pair.  This is the
same literal two-slot exhaustion used for the original consumed mask. -/
private theorem exists_branch_of_serial
    {N : RawIncidence} (path : N.LinePathWellFormed)
    (p : N.Definition73AtomBranchPresentationFamily)
    {atom : N.Atom} {bottom top : N.Edge}
    (serial : N.SerialAt atom bottom top) :
    ∃ branch : Bool, branchBottomEdge p (atom, branch) = bottom ∧
      branchTopEdge p (atom, branch) = top := by
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
    (N.edgeAtAtomOnSide_iff atom .bottom bottom).mp serial.1
  have member := (N.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩
  rcases (p atom).bottom_exhaustive port member with first | second
  · have lowerEq : bottom = N.portEdge (p atom).bottomFirst := by
      rw [← edgeEq, first]
    have edges := N.serialAt_edges_eq_of_same_atom_line path
      (line := N.lineOfEdge bottom) rfl (by rw [lowerEq]) serial
      (by
        refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge (p atom).first_serial.1, ?_,
          (p atom).first_serial.2.2⟩
        exact (N.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨(p atom).topFirst, ((N.mem_topPortsAt _ _).mp (p atom).first_serial.2.1).1,
            ((N.mem_topPortsAt _ _).mp (p atom).first_serial.2.1).2, rfl⟩)
    exact ⟨false, edges.1.symm, edges.2.symm⟩
  · have lowerEq : bottom = N.portEdge (p atom).bottomSecond := by
      rw [← edgeEq, second]
    have edges := N.serialAt_edges_eq_of_same_atom_line path
      (line := N.lineOfEdge bottom) rfl (by rw [lowerEq]) serial
      (by
        refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge (p atom).second_serial.1, ?_,
          (p atom).second_serial.2.2⟩
        exact (N.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨(p atom).topSecond, ((N.mem_topPortsAt _ _).mp (p atom).second_serial.2.1).1,
            ((N.mem_topPortsAt _ _).mp (p atom).second_serial.2.1).2, rfl⟩)
    exact ⟨true, edges.1.symm, edges.2.symm⟩

/-- The actual omitted original ports yield the ORIENTED bottom-fixed,
top-free serial pair.  `SimplePairAt` alone forgets this orientation. -/
private theorem internal_whole_oriented_pair
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    ∃ atom : (M).Atom, (M).atomKind atom = .O ∧ atom ∉ selection ∧
      (Whole).SerialAt atom
        (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val
        (internalFreeEdge data wf selection ⟨edgeClass, internal⟩) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let top := orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort internal.val internal.property.1)
  let bottom := orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort internal.val internal.property.2.1)
  have ports := internal_pair_original_ports data wf selection edgeClass internal
  obtain ⟨topBond, topEdge⟩ := top.property
  obtain ⟨bottomBond, bottomEdge⟩ := bottom.property
  have sameOriginal : (M).SameMaximalOvSegment ((M).portEdge top.val)
      ((M).portEdge bottom.val) := by
    rw [topEdge, bottomEdge]
    exact (M).sameMaximalOvSegment_trans
      ((M).sameMaximalOvSegment_symm
        (segment.sameMaximalOvSegment_firstEdge_of_mem
          ((mem_bondsInSegment segment topBond.val).mp topBond.property)))
      (segment.sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment segment bottomBond.val).mp bottomBond.property))
  have classified := (M).eq_or_serialPortsAt_of_sameMaximalOvSegment hp ha
    (p := top.val) (q := bottom.val) ports.2.2.2.2.2.1 sameOriginal
  rcases classified with equal | ⟨kind, serial⟩
  · have sides := congrArg (M).portSide equal
    rw [ports.2.2.2.1, ports.2.2.2.2.1] at sides
    cases sides
  · have originalPair : (M).Definition73SerialPairAt ((M).portAtom bottom.val)
        bottom.val top.val := by
      refine ⟨((M).mem_bottomPortsAt _ _).mpr ⟨rfl, ports.2.2.2.2.1⟩,
        ((M).mem_topPortsAt _ _).mpr ⟨ports.2.2.2.2.2.1,
          ports.2.2.2.1⟩, ?_⟩
      exact serial.2.2.symm
    have cutPair := (generalCut_definition73SerialPairAt_iff hp ha selection
      ((M).portAtom bottom.val) bottom.val top.val).mpr originalPair
    have wholeSerial : (Whole).SerialAt ((M).portAtom bottom.val)
        ((Whole).portEdge bottom.val) ((Whole).portEdge top.val) := by
      refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge cutPair.1, ?_, cutPair.2.2⟩
      exact ((Whole).edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨top.val, (((Whole).mem_topPortsAt _ _).mp cutPair.2.1).1,
          (((Whole).mem_topPortsAt _ _).mp cutPair.2.1).2, rfl⟩
    refine ⟨(M).portAtom bottom.val, ?_, ?_, ?_⟩
    · rw [← ports.2.2.2.2.2.1]
      exact kind
    · rw [← ports.2.2.2.2.2.1]
      exact ports.2.2.2.2.2.2
    · rw [ports.2.1, ports.2.2.1] at wholeSerial
      exact wholeSerial

/-- Every fixed-side affected bond has an actual fixed-child oriented
O branch with its own new fixed end below and the original affected STAR
above.  All witnesses are chosen before phases, clocks, and tests. -/
theorem fixed_bond_child_branch_geometry
    (p : (M).Definition73AtomBranchPresentationFamily)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    let star := starBlocksOutputEquiv data wf selection false
      (Sum.inr ⟨edgeClass, bond⟩)
    let copy := internalCopyForBond data wf selection edgeClass bond
    ∃ coordinate : (Out).Atom × Bool,
      (Out).atomKind coordinate.1 = .O ∧
      branchTopEdge pB coordinate = star.val ∧
      branchBottomEdge pB coordinate =
        (createdFixedOutput data wf selection edgeClass copy).val ∧
      (Out).SimplePairAt coordinate.1
        (createdFixedOutput data wf selection edgeClass copy).val star.val := by
  intro pB star copy
  let internal := internalOfBond data wf selection edgeClass bond
  let whole := internalFreeEdge data wf selection ⟨edgeClass, internal⟩
  obtain ⟨originalAtom, kind, omitted, wholeSerial⟩ :=
    internal_whole_oriented_pair data wf selection edgeClass internal
  let r := generalCutOutputRealization data wf selection false
  let retained : ComponentRestrictionAtom (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection false) :=
    ⟨originalAtom, (generalCutOutput_atom_mem_iff data wf selection false originalAtom).mpr
      (decide_eq_false omitted)⟩
  let atom := r.atomEquiv retained
  let fixed := createdFixedOutput data wf selection edgeClass copy
  have localEq := internalOfBond_local data wf selection edgeClass bond
  have starWhole : (generalCutOutputEdgeEquiv data wf selection false star.val).val = whole := by
    let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond.val
    let named := generalCutStarNamedEquiv hp ha selection
      ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
    have source : generalCutStarEdgeEquiv hp ha selection named =
        originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond.val⟩) := by
      apply Subtype.ext
      exact generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond.val
    have same := (outputOriginalStar_bond data wf selection false edgeClass bond).trans source.symm
    change generalCutStarEdgeEquiv hp ha selection
      (generalCutOutputStarSumEquiv data wf selection (Sum.inr star)) =
        generalCutStarEdgeEquiv hp ha selection named at same
    have decoded := congrArg Subtype.val
      ((generalCutStarEdgeEquiv hp ha selection).injective same)
    change (generalCutOutputEdgeEquiv data wf selection false star.val).val = named.val at decoded
    rw [decoded]
    change generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge.val⟩) = _
    rw [localEq]
    rfl
  have fixedWhole : (generalCutOutputEdgeEquiv data wf selection false fixed.val).val =
      (internalFixedCopy data wf selection ⟨edgeClass, internal⟩).val :=
    congrArg Subtype.val (createdFixedOutput_whole data wf selection edgeClass copy)
  have outputSerial : (Out).SerialAt atom fixed.val star.val := by
    have mapped := (r.serialAt_iff retained
      (r.edgeEquiv.symm fixed.val) (r.edgeEquiv.symm star.val)).mpr
      (by
        change (Whole).SerialAt originalAtom
          (generalCutOutputEdgeEquiv data wf selection false fixed.val).val
          (generalCutOutputEdgeEquiv data wf selection false star.val).val
        rw [fixedWhole, starWhole]
        exact wholeSerial)
    simpa only [Equiv.apply_symm_apply] using mapped
  let path := (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
  obtain ⟨branch, bottomRead, topRead⟩ :=
    exists_branch_of_serial path pB outputSerial
  let coordinate : (Out).Atom × Bool := (atom, branch)
  have fixedForm : (Out).edgeForm fixed.val = .nonemptyEnd .fixed :=
    ((Out).mem_fixedEndEdges _).mp fixed.property
  have freeForm : (Out).edgeForm star.val = .nonemptyEnd .free := by
    rw [← generalCutOutputEdgeEquiv_edgeForm, starWhole]
    exact (internal_pair_original_ports data wf selection edgeClass internal).1
  refine ⟨coordinate, ?_, topRead, bottomRead, fixedForm, freeForm, ?_⟩
  · exact (r.atomKind_map retained).trans kind
  · exact Or.inl outputSerial

/-- The branch coordinate chosen by the actual oriented pair, before any
phase, clock, epsilon, or test. -/
def bondBranch
    (p : (M).Definition73AtomBranchPresentationFamily)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) : (Out).Atom × Bool :=
  Classical.choose (fixed_bond_child_branch_geometry data wf selection p edgeClass bond)

theorem bondBranch_geometry
    (p : (M).Definition73AtomBranchPresentationFamily)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    let star := starBlocksOutputEquiv data wf selection false
      (Sum.inr ⟨edgeClass, bond⟩)
    let copy := internalCopyForBond data wf selection edgeClass bond
    (Out).atomKind (bondBranch data wf selection p edgeClass bond).1 = .O ∧
      branchTopEdge pB (bondBranch data wf selection p edgeClass bond) = star.val ∧
      branchBottomEdge pB (bondBranch data wf selection p edgeClass bond) =
        (createdFixedOutput data wf selection edgeClass copy).val ∧
      (Out).SimplePairAt (bondBranch data wf selection p edgeClass bond).1
        (createdFixedOutput data wf selection edgeClass copy).val star.val :=
  Classical.choose_spec (fixed_bond_child_branch_geometry data wf selection p edgeClass bond)

/-- The relevant source consumed-neighbor index of an internal omitted
atom is the preceding upper-bond index, literally `j - 1`. -/
private def neighborOfInternal
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    Neighbor (canonicalOriginalSegment hp edgeClass.val) :=
  ⟨internal.val.val - 1, by
    have positive := internal.property.1
    have bounded := internal.property.2.1
    omega⟩

private theorem neighborOfInternal_atom
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    neighborAtom hp (canonicalOriginalSegment hp edgeClass.val)
        (neighborOfInternal data wf selection edgeClass internal) =
      (atomBondCountIndexEquiv hp ha
        (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) internal.val).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let index := neighborOfInternal data wf selection edgeClass internal
  let upperIndex : Fin (bondEdgesHighToLow segment).length :=
    ⟨index.val, by
      have bound : index.val < (bondEdgesHighToLow segment).length - 1 := index.isLt
      omega⟩
  have sourceAtom : (hp).bondOrientation.childAtom (upperBond segment index).val =
      neighborAtom hp segment index := by
    apply (hp).eq_atom_of_edgeAtAtomOnSide
      ((hp).bondOrientation.parentVia_endpoints (upperBond segment index).val).2.2
      ((M).serialAt_oSerialAtom (neighbor_oSerialNext hp segment index)).2.1
  have indexEq : upperIndex.succ = internal.val := by
    apply Fin.ext
    dsimp [upperIndex, index, neighborOfInternal]
    have positive := internal.property.1
    omega
  change neighborAtom hp segment index = _
  calc
    neighborAtom hp segment index =
        (hp).bondOrientation.childAtom (upperBond segment index).val := sourceAtom.symm
    _ = (atomBondCountIndexEquiv hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) upperIndex.succ).val := by
          exact childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv hp ha segment
            (canonicalOriginalSegment_isMaximal hp edgeClass.val)
            (affectedClass_atoms_nonempty hp selection edgeClass) upperIndex
    _ = _ := by rw [indexEq]

/-- The unselected part of the original consumed-neighbor carrier. -/
private abbrev OmittedNeighbor (edgeClass : AffectedOriginalClass hp selection) :=
  {i : Neighbor (canonicalOriginalSegment hp edgeClass.val) //
    neighborAtom hp (canonicalOriginalSegment hp edgeClass.val) i ∉ selection}

private theorem neighbor_atom_index
    (edgeClass : AffectedOriginalClass hp selection)
    (i : Neighbor (canonicalOriginalSegment hp edgeClass.val)) :
    neighborAtom hp (canonicalOriginalSegment hp edgeClass.val) i =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass)
        ⟨i.val + 1, by have := i.isLt; omega⟩).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  have sourceAtom : (hp).bondOrientation.childAtom (upperBond segment i).val =
      neighborAtom hp segment i :=
    (hp).eq_atom_of_edgeAtAtomOnSide
      ((hp).bondOrientation.parentVia_endpoints (upperBond segment i).val).2.2
      ((M).serialAt_oSerialAtom (neighbor_oSerialNext hp segment i)).2.1
  exact sourceAtom.symm.trans
    (childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      ⟨i.val, by
        have bound : i.val < (bondEdgesHighToLow segment).length - 1 := i.isLt
        omega⟩)

private def internalFromNeighbor (edgeClass : AffectedOriginalClass hp selection)
    (i : OmittedNeighbor data wf selection edgeClass) :
    InternalUnselected (affectedSelectedIndices hp ha selection edgeClass) := by
  refine ⟨⟨i.val.val + 1, by have := i.val.isLt; omega⟩,
    ?_, ?_, ?_⟩
  · change 0 < i.val.val + 1
    omega
  · change i.val.val + 1 < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length
    have bound := i.val.isLt
    omega
  ·
    intro chosen
    apply i.property
    rw [neighbor_atom_index data wf selection edgeClass i.val]
    exact (mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection _).mp chosen

/-- The exact index shift `j ↔ j - 1` retains the original atom and
excludes selected atoms, endpoints and inherited fixed ends. -/
private def internalOmittedNeighborEquiv (edgeClass : AffectedOriginalClass hp selection) :
    InternalUnselected (affectedSelectedIndices hp ha selection edgeClass) ≃
      OmittedNeighbor data wf selection edgeClass where
  toFun internal := ⟨neighborOfInternal data wf selection edgeClass internal, by
    rw [neighborOfInternal_atom]
    intro chosen
    exact internal.property.2.2 ((mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection internal.val).mpr chosen)⟩
  invFun := internalFromNeighbor data wf selection edgeClass
  left_inv := by
    intro internal
    apply Subtype.ext
    apply Fin.ext
    change internal.val.val - 1 + 1 = internal.val.val
    have := internal.property.1
    omega
  right_inv := by
    intro i
    apply Subtype.ext
    apply Fin.ext
    change (i.val.val + 1) - 1 = i.val.val
    omega

/-- Actual fixed-child branch coordinates selected by the ORIGINAL mask.
This is defined without reference to the bond chart or its range. -/
abbrev FixedConsumedBranch
    (p : (M).Definition73AtomBranchPresentationFamily) :=
  {c : (Out).Atom × Bool //
    ((generalCutOutputAtomEquiv data wf selection false c.1).val, c.2) ∈
      ActualMaskedBranchRemainder.actualConsumedMask hp p selection}

private def omittedNeighborChild
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      OmittedNeighbor data wf selection edgeClass) : FixedConsumedBranch data wf selection p := by
  let old := affectedNeighborCoordinate hp p selection ⟨entry.1, entry.2.val⟩
  let atom := (generalCutOutputAtomEquiv data wf selection false).symm
    ⟨old.1, decide_eq_false entry.2.property⟩
  refine ⟨(atom, old.2), ?_⟩
  change (((generalCutOutputAtomEquiv data wf selection false)
    ((generalCutOutputAtomEquiv data wf selection false).symm _)).val, old.2) ∈ _
  rw [Equiv.apply_symm_apply]
  exact (ActualMaskedBranchRemainder.mem_actualConsumedMask hp p selection old).mpr
    ⟨⟨entry.1, entry.2.val⟩, rfl⟩

private theorem omittedNeighborChild_readback
    (p : (M).Definition73AtomBranchPresentationFamily)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      OmittedNeighbor data wf selection edgeClass) :
    let c := omittedNeighborChild data wf selection p entry
    ((generalCutOutputAtomEquiv data wf selection false c.val.1).val, c.val.2) =
      affectedNeighborCoordinate hp p selection ⟨entry.1, entry.2.val⟩ := by
  dsimp [omittedNeighborChild]
  rw [Equiv.apply_symm_apply]

private theorem fixedBranch_name_injective : Function.Injective
    (fun c : (Out).Atom × Bool =>
      ((generalCutOutputAtomEquiv data wf selection false c.1).val, c.2)) := by
  intro a b same
  change ((generalCutOutputAtomEquiv data wf selection false a.1).val, a.2) =
    ((generalCutOutputAtomEquiv data wf selection false b.1).val, b.2) at same
  apply Prod.ext
  · exact (generalCutOutputAtomEquiv data wf selection false).injective
      (Subtype.ext (congrArg Prod.fst same))
  · exact congrArg (fun pair : (M).Atom × Bool => pair.2) same

private def omittedNeighborChildEquiv
    (p : (M).Definition73AtomBranchPresentationFamily) :
    (Σ edgeClass : AffectedOriginalClass hp selection,
      OmittedNeighbor data wf selection edgeClass) ≃ FixedConsumedBranch data wf selection p :=
  Equiv.ofBijective (omittedNeighborChild data wf selection p) (by
    constructor
    · intro a b same
      have labels := congrArg (fun c : FixedConsumedBranch data wf selection p =>
        ((generalCutOutputAtomEquiv data wf selection false c.val.1).val, c.val.2)) same
      rw [omittedNeighborChild_readback, omittedNeighborChild_readback] at labels
      have neighbors := affectedNeighborCoordinate_injective hp p selection labels
      rcases a with ⟨ca, ia⟩
      rcases b with ⟨cb, ib⟩
      have classes : ca = cb := congrArg Sigma.fst neighbors
      subst cb
      have indices := eq_of_heq (Sigma.mk.inj neighbors).2
      have members : ia = ib := Subtype.ext indices
      subst ib
      rfl
    · intro c
      obtain ⟨⟨edgeClass, index⟩, original⟩ :=
        (ActualMaskedBranchRemainder.mem_actualConsumedMask hp p selection _).mp c.property
      have omitted : neighborAtom hp (canonicalOriginalSegment hp edgeClass.val) index ∉ selection := by
        have atoms := congrArg Prod.fst original
        change neighborAtom hp (canonicalOriginalSegment hp edgeClass.val) index =
          (generalCutOutputAtomEquiv data wf selection false c.val.1).val at atoms
        rw [atoms]
        exact of_decide_eq_false (generalCutOutputAtomEquiv data wf selection false c.val.1).property
      let entry : Σ edgeClass : AffectedOriginalClass hp selection,
          OmittedNeighbor data wf selection edgeClass := ⟨edgeClass, index, omitted⟩
      refine ⟨entry, Subtype.ext (fixedBranch_name_injective data wf selection ?_)⟩
      exact (omittedNeighborChild_readback data wf selection p entry).trans original)

/-- Arbitrary single-cut bijection to the fixed child's independently
specified restricted original mask. It consumes exactly these literal
atom/Bool coordinates, not every O branch of the child. -/
def fixedBondsConsumedBranchEquiv
    (p : (M).Definition73AtomBranchPresentationFamily) :
    (Σ edgeClass : AffectedOriginalClass hp selection,
      BondOnSide data wf selection false edgeClass) ≃ FixedConsumedBranch data wf selection p :=
  (fixedBondsInternalEquiv data wf selection).trans
    ((Equiv.sigmaCongrRight fun edgeClass =>
      internalOmittedNeighborEquiv data wf selection edgeClass).trans
        (omittedNeighborChildEquiv data wf selection p))

private def literalTopPort (p : (M).Definition73AtomBranchPresentationFamily)
    (c : (M).Atom × Bool) : (M).Port :=
  if c.2 then (p c.1).topSecond else (p c.1).topFirst

private theorem literalTopPort_edge (p : (M).Definition73AtomBranchPresentationFamily)
    (c : (M).Atom × Bool) : (M).portEdge (literalTopPort data p c) = branchTopEdge p c := by
  rcases c with ⟨atom, branch⟩
  cases branch <;> rfl

private theorem literalTopPort_side (p : (M).Definition73AtomBranchPresentationFamily)
    (c : (M).Atom × Bool) : (M).portSide (literalTopPort data p c) = .top := by
  rcases c with ⟨atom, branch⟩
  cases branch
  · exact (((M).mem_topPortsAt atom _).mp (p atom).topFirst_mem).2
  · exact (((M).mem_topPortsAt atom _).mp (p atom).topSecond_mem).2

private theorem neighbor_top_port (p : (M).Definition73AtomBranchPresentationFamily)
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    literalTopPort data p (neighborCoordinate hp p
        (canonicalOriginalSegment hp edgeClass.val)
        (neighborOfInternal data wf selection edgeClass internal)) =
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
        (Incidence.topPort internal.val internal.property.1)).val := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let i := neighborOfInternal data wf selection edgeClass internal
  have ordered : Incidence.topPort internal.val internal.property.1 =
      PortIndex.bondPortIndexEquiv (bondEdgesHighToLow segment).length
        (⟨i.val, by
          have bound : i.val < (bondEdgesHighToLow segment).length - 1 := i.isLt
          omega⟩, .top) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change internal.val.val = internal.val.val - 1 + 1
      have := internal.property.1
      omega
    · rfl
  apply (hp).eq_port_of_same_edge_on_side
  · rw [literalTopPort_edge, (neighborCoordinate_spec hp p segment i).2.2, ordered,
      orderedOriginalBondPortEquiv_edge]
    rfl
  · exact literalTopPort_side data p _
  · exact orderedOriginalBondPortEquiv_side hp segment _

private theorem fixedBondStar_whole
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    (generalCutOutputEdgeEquiv data wf selection false
      (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)).val).val =
      internalFreeEdge data wf selection
        ⟨edgeClass, fixedBondInternalEquiv data wf selection edgeClass bond⟩ := by
  let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond.val
  let named := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have source : generalCutStarEdgeEquiv hp ha selection named =
      originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond.val⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond.val
  have same := (outputOriginalStar_bond data wf selection false edgeClass bond).trans source.symm
  change generalCutStarEdgeEquiv hp ha selection
    (generalCutOutputStarSumEquiv data wf selection (Sum.inr
      (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)))) =
      generalCutStarEdgeEquiv hp ha selection named at same
  have decoded := congrArg Subtype.val
    ((generalCutStarEdgeEquiv hp ha selection).injective same)
  change (generalCutOutputEdgeEquiv data wf selection false
    (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)).val).val =
      named.val at decoded
  rw [decoded]
  change generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge.val⟩) = _
  rw [internalOfBond_local]
  rfl

private theorem branchTop_injective {N : RawIncidence}
    (path : N.LinePathWellFormed) (p : N.Definition73AtomBranchPresentationFamily) :
    Function.Injective (branchTopEdge p) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ same
  have atoms : a = b := path.eq_atom_of_edgeAtAtomOnSide
    (branch_serial p (a, i)).2.1 (by rw [same]; exact (branch_serial p (b, j)).2.1)
  subst b
  have distinct : N.portEdge (p a).topFirst ≠ N.portEdge (p a).topSecond := by
    intro edges
    exact (p a).topFirst_ne_second (path.eq_port_of_same_edge_on_side edges
      ((N.mem_topPortsAt _ _).mp (p a).topFirst_mem).2
      ((N.mem_topPortsAt _ _).mp (p a).topSecond_mem).2)
  cases i <;> cases j <;> simp_all [branchTopEdge]

/-- The mask-carrier bijection agrees with the actual oriented simple
pair, including its literal Bool branch slot. This is not an alignment
assumption supplied by the caller. -/
theorem fixedBondsConsumedBranchEquiv_val
    (p : (M).Definition73AtomBranchPresentationFamily)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    (fixedBondsConsumedBranchEquiv data wf selection p ⟨edgeClass, bond⟩).val =
      bondBranch data wf selection p edgeClass bond := by
  let c := fixedBondsConsumedBranchEquiv data wf selection p ⟨edgeClass, bond⟩
  let internal := fixedBondInternalEquiv data wf selection edgeClass bond
  let r := generalCutOutputRealization data wf selection false
  let pB := generalCutOutputBranchPresentationFamily data wf selection false
    (generalCutOriginalBranchPresentationFamily hp ha selection p)
  have original : ((generalCutOutputAtomEquiv data wf selection false c.val.1).val, c.val.2) =
      neighborCoordinate hp p (canonicalOriginalSegment hp edgeClass.val)
        (neighborOfInternal data wf selection edgeClass internal) :=
    omittedNeighborChild_readback data wf selection p
      ⟨edgeClass, internalOmittedNeighborEquiv data wf selection edgeClass internal⟩
  have topRead : (generalCutOutputEdgeEquiv data wf selection false
      (branchTopEdge pB c.val)).val = (Whole).portEdge (literalTopPort data p
        ((generalCutOutputAtomEquiv data wf selection false c.val.1).val, c.val.2)) := by
    have read := (restriction_branch_edges r
      (generalCutOriginalBranchPresentationFamily hp ha selection p) c.val).2
    refine read.trans ?_
    cases c.val.2 <;> rfl
  have topEq : branchTopEdge pB c.val =
      (starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)).val := by
    apply (generalCutOutputEdgeEquiv data wf selection false).injective
    apply Subtype.ext
    rw [topRead, original, neighbor_top_port,
      (internal_pair_original_ports data wf selection edgeClass internal).2.1,
      fixedBondStar_whole]
  apply branchTop_injective
    (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed pB
  exact topEq.trans (bondBranch_geometry data wf selection p edgeClass bond).2.1.symm



open MeasureTheory ActualCutClassProduct ActualClassConditionalMeasure
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutAnchorFree

/-- The actual fixed child's printed branch residual is its own integrated
STAR value minus its actual copied fixed end. No state lies on an assumed
ambient almost-everywhere slice, and all clocks remain in the input. -/
theorem bondBranch_printedResidual
    (p : (M).Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d Out)
    (input : Definition73RealAssociatedVariables d Out)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    branchPrintedResidual pB epsilon
        (definition73GlueFixedPhase d Out fixed input.1, input.2)
        (bondBranch data wf selection p edgeClass bond) =
      input.1 (starBlocksOutputEquiv data wf selection false
        (Sum.inr ⟨edgeClass, bond⟩)) -
      fixed (createdFixedOutput data wf selection edgeClass
        (internalCopyForBond data wf selection edgeClass bond)) := by
  intro pB
  have geometry := bondBranch_geometry data wf selection p edgeClass bond
  rw [branchPrintedResidual_of_overlap pB epsilon _ _ geometry.1,
    geometry.2.1, geometry.2.2.1]
  exact congrArg₂ (fun x y : PhasePoint d => x - y)
    (definition73GlueFixedPhase_apply_star d Out fixed input.1 _)
    (definition73GlueFixedPhase_apply_fixed d Out fixed input.1 _)

/-- Substitution into the actual Definition 8.12 parameter tuple reads the
SAME outer free input at the genuine class anchor. The original fixed
parameters and every input clock remain supplied, for arbitrary selection. -/
theorem bondBranch_actualParameterizedResidual
    (p : (M).Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (input : Definition73RealAssociatedVariables d Out)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    branchPrintedResidual pB epsilon
        (generalCutOutputParameterizedState data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed outer) input)
        (bondBranch data wf selection p edgeClass bond) =
      input.1 (starBlocksOutputEquiv data wf selection false
        (Sum.inr ⟨edgeClass, bond⟩)) -
      outer.1 (generalCutAnchorFreeStar data wf selection edgeClass) := by
  intro pB
  rw [generalCutOutputParameterizedState,
    bondBranch_printedResidual, createdFixedOutput_phase]

private instance fixedConsumedBranchFintype
    (p : (M).Definition73AtomBranchPresentationFamily) :
    Fintype (FixedConsumedBranch data wf selection p) := Fintype.ofFinite _

private theorem consumedBranch_geometry
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : FixedConsumedBranch data wf selection p) :
    let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    (Out).atomKind c.val.1 = .O ∧
      branchTopEdge pB c.val =
        (starBlocksOutputEquiv data wf selection false (Sum.inr entry)).val ∧
      branchBottomEdge pB c.val =
        (createdFixedOutput data wf selection entry.1
          (internalCopyForBond data wf selection entry.1 entry.2)).val := by
  intro entry pB
  have same : bondBranch data wf selection p entry.1 entry.2 = c.val :=
    (fixedBondsConsumedBranchEquiv_val data wf selection p entry.1 entry.2).symm.trans
      (congrArg Subtype.val ((fixedBondsConsumedBranchEquiv data wf selection p).apply_symm_apply c))
  have geometry := bondBranch_geometry data wf selection p entry.1 entry.2
  rw [same] at geometry
  exact ⟨geometry.1, geometry.2.1, geometry.2.2.1⟩

/-- Native fixed-edge reader of the actual marked child branch. Only the
proof of fixedness uses the chart; its value is the literal bottom edge. -/
def consumedBranchFixedEnd
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : FixedConsumedBranch data wf selection p) : Definition73FixedEdge Out := by
  let pB := generalCutOutputBranchPresentationFamily data wf selection false
    (generalCutOriginalBranchPresentationFamily hp ha selection p)
  refine ⟨branchBottomEdge pB c.val, ?_⟩
  rw [(consumedBranch_geometry data wf selection p c).2.2]
  exact (createdFixedOutput data wf selection _ _).property

private theorem consumedBranchFixedEnd_eq_copy
    (p : (M).Definition73AtomBranchPresentationFamily)
    (c : FixedConsumedBranch data wf selection p) :
    let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
    consumedBranchFixedEnd data wf selection p c =
      createdFixedOutput data wf selection entry.1
        (internalCopyForBond data wf selection entry.1 entry.2) :=
  Subtype.ext (consumedBranch_geometry data wf selection p c).2.2

/-- On the native marked-branch carrier, the residual used by its own
Dirac factor is exactly top STAR minus fixed bottom, with every clock and
the original epsilon still supplied to the literal printed expression. -/
theorem consumedBranch_printedResidual
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d Out)
    (input : Definition73RealAssociatedVariables d Out)
    (c : FixedConsumedBranch data wf selection p) :
    let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
    let pB := generalCutOutputBranchPresentationFamily data wf selection false
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    branchPrintedResidual pB epsilon
        (definition73GlueFixedPhase d Out fixed input.1, input.2) c.val =
      input.1 (starBlocksOutputEquiv data wf selection false (Sum.inr entry)) -
        fixed (consumedBranchFixedEnd data wf selection p c) := by
  intro entry pB
  have geometry := consumedBranch_geometry data wf selection p c
  rw [branchPrintedResidual_of_overlap pB epsilon _ _ geometry.1, geometry.2.1]
  exact congrArg₂ (fun x y : PhasePoint d => x - y)
    (definition73GlueFixedPhase_apply_star d Out fixed input.1 _)
    (definition73GlueFixedPhase_apply_fixed d Out fixed input.1
      (consumedBranchFixedEnd data wf selection p c))

/-- The exact phase-coordinate reindexing, not a source-dependent map. -/
def fixedConsumedPhaseEquiv
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ) :
    FixedClassPhases data wf selection d ≃ᵐ
      (FixedConsumedBranch data wf selection p → PhasePoint d) where
  toFun z c :=
    let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
    z entry.1 entry.2
  invFun z edgeClass bond :=
    z (fixedBondsConsumedBranchEquiv data wf selection p ⟨edgeClass, bond⟩)
  left_inv := by
    intro z
    funext edgeClass bond
    change (fun entry : Σ c : AffectedOriginalClass hp selection,
        BondOnSide data wf selection false c => z entry.1 entry.2)
      ((fixedBondsConsumedBranchEquiv data wf selection p).symm
        ((fixedBondsConsumedBranchEquiv data wf selection p) ⟨edgeClass, bond⟩)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    funext c
    change z ((fixedBondsConsumedBranchEquiv data wf selection p)
      ((fixedBondsConsumedBranchEquiv data wf selection p).symm c)) = z c
    rw [Equiv.apply_symm_apply]
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro c
    let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
    exact (measurable_pi_apply entry.2).comp (measurable_pi_apply entry.1)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro edgeClass
    apply measurable_pi_iff.mpr
    intro bond
    exact measurable_pi_apply
      (fixedBondsConsumedBranchEquiv data wf selection p ⟨edgeClass, bond⟩)

/-- The independently specified child partial law is a residual Dirac
at EACH literal marked branch's own fixed bottom edge. Unconsumed O/C
branches, radial/contact factors and clocks are not removed. -/
def fixedConsumedCopyMeasure
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d Out) :
    Measure (FixedConsumedBranch data wf selection p → PhasePoint d) :=
  Measure.pi fun c => definition814SerialResidualDirac
    (fixed (consumedBranchFixedEnd data wf selection p c))

private theorem fixedConsumedCopyMeasure_eq_dirac
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d Out) :
    fixedConsumedCopyMeasure data wf selection p d fixed =
      Measure.dirac (fun c => fixed (consumedBranchFixedEnd data wf selection p c)) := by
  unfold fixedConsumedCopyMeasure
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact finitePiDirac _

/-- Exact equality at the genuine dependent fixed tuple, for EVERY outer
input. The target is indexed by the actual child mask, not by original
bonds, and keeps distinct branches even when copied values coincide. -/
theorem fixedClassCopyFiber_map_consumedBranches
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (free : VectorPhaseBlocksOnSide data wf selection d true)
    (times : (generalCutOutputData data wf selection true).incidence.Atom → ℝ) :
    (fixedClassCopyFiber data wf selection d free.2).map
        (fixedConsumedPhaseEquiv data wf selection p d) =
      fixedConsumedCopyMeasure data wf selection p d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            (vectorStarReader data wf selection d true free, times))) := by
  rw [fixedClassCopyFiber_eq_dirac,
    Measure.map_dirac' (fixedConsumedPhaseEquiv data wf selection p d).measurable,
    fixedConsumedCopyMeasure_eq_dirac]
  apply congrArg Measure.dirac
  funext c
  rw [consumedBranchFixedEnd_eq_copy, createdFixedOutput_phase]
  let entry := (fixedBondsConsumedBranchEquiv data wf selection p).symm c
  change free.2 entry.1 (freeAnchorBond data wf selection entry.1) =
    vectorStarReader data wf selection d true free
      (generalCutAnchorFreeStar data wf selection entry.1)
  rw [← starBlocksOutputEquiv_freeAnchor]
  exact (vectorStarReader_bond data wf selection d true free entry.1
    (freeAnchorBond data wf selection entry.1)).symm

open ActualStarVectorMeasureGluing
open scoped ENNReal

/-- Consumer retaining untouched fixed-side volume and the SAME arbitrary
joint measurable input. This changes only the consumed vector coordinates;
it does not assert the complete singular child-operator identity. -/
theorem lintegral_fixedVectorBlockFiber_consumedBranches
    (p : (M).Definition73AtomBranchPresentationFamily) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (free : VectorPhaseBlocksOnSide data wf selection d true)
    (times : (generalCutOutputData data wf selection true).incidence.Atom → ℝ)
    {Q : (UntouchedOnSide data wf selection false → PhasePoint d) ×
      (FixedConsumedBranch data wf selection p → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ z, Q (z.1, fixedConsumedPhaseEquiv data wf selection p d z.2)
      ∂fixedVectorBlockFiber data wf selection d free) =
      ∫⁻ untouched, ∫⁻ branches, Q (untouched, branches)
        ∂fixedConsumedCopyMeasure data wf selection p d
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed
              (vectorStarReader data wf selection d true free, times))) := by
  let chart := fixedConsumedPhaseEquiv data wf selection p d
  have mapped := fixedClassCopyFiber_map_consumedBranches data wf selection p d
    originalFixed free times
  rw [fixedClassCopyFiber_eq_dirac, Measure.map_dirac' chart.measurable] at mapped
  rw [← mapped]
  simp_rw [lintegral_dirac]
  exact lintegral_fixedVectorBlockFiber data wf selection d free
    (hQ.comp (measurable_fst.prodMk (chart.measurable.comp measurable_snd)))

end
end Boltzmann.Molecule.ReviewerP814FixedConsumedBranchEquiv
