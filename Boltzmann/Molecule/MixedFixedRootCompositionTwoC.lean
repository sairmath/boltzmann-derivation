module

public import Boltzmann.Molecule.MixedFixedRootCompositionSteps
public import Boltzmann.Molecule.ActualFreeChildClassPreservation
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutCForms
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Section14BackwardStateFixedPoint
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopSource
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition812GeneralCutPhaseEmbedding
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition814GeneralCutOutputBoundaryKernels

/-!
# The C `{2}` leaf law: a collision atom whose two fixed ends lie on one side

Locked arXiv:2408.07818v3, Definition 8.3 and Definition 8.12 (printed
pp. 68–72), Proposition 8.14 and Remark 8.15 (pp. 72–73), and the proof of
Proposition 9.3 on p. 78, for a co-singleton cut whose fixed output is one
collision atom with its two fixed ends both bottom or both top.

Every raw law involved is a Dirac mass or zero, according to whether the
boundary has a complete regular-contact extension. The law is therefore
proved from an exact correspondence of regular-contact STATES:
* an original regular state reads, through the cut, as a free regular state
  and a fixed regular state whose fixed ends carry exactly the copied
  boundary of that free state (Definition 8.12);
* conversely, a free regular state and a fixed regular state at the copied
  boundary of the free state recover an original regular state. The copied
  boundary makes the new fixed copies agree with their anchors, and the free
  regular state makes every original affected bond class constant, using the
  existing preservation of original classes in the free child.
Both-bottom leaves use the forward raw laws over bottom phases; both-top
leaves use the existing backward raw laws over top phases. The boundary
ends are relabelled by the inherited original ends.

Not claimed: a law for a C `{2}` leaf with one top and one bottom fixed end,
any fixed-root (Section 14.3) source, or any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutFixedData RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutArity RawIncidence.OvSegment.GeneralCutInheritedEnds
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualCutStarVectorSplit ActualNativeFreeSpine ActualProfileCutTree
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open RegularJointBackwardAssembly BackwardRawTopReadback Section14BackwardFixedPoint
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-! ## Regular-contact states through one actual cut -/

section Generic

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Reassemble the complete whole-cut state from both outputs: the same
literal edge/atom partition as the existing original-state recovery. -/
def wholeOf {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    Definition73AllEdgeRealAssociatedVariables d (Whole) :=
  ((fun edge => Sum.elim pair.1.1 pair.2.1
      ((generalCutOutputEdgeSumEquiv data wf selection).symm edge)),
    fun atom => Sum.elim pair.1.2 pair.2.2
      ((generalCutOutputAtomSumEquiv data wf selection).symm atom))

theorem recoverOriginalCutPair_eq_wholeOf {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    recoverOriginalCutPair data wf selection d pair =
      (recoverOriginalPhases hp ha selection d (wholeOf data wf selection pair).1,
        (wholeOf data wf selection pair).2) := rfl

theorem outputState_wholeOf_true {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    generalCutOutputState data wf selection true (wholeOf data wf selection pair) = pair.1 := by
  apply Prod.ext
  · funext edge
    rw [generalCutOutputState_phase]
    change Sum.elim pair.1.1 pair.2.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
      (generalCutOutputEdgeEquiv data wf selection true edge).val) = pair.1.1 edge
    rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
    rfl
  · funext atom
    rw [generalCutOutputState_time]
    change Sum.elim pair.1.2 pair.2.2 ((generalCutOutputAtomSumEquiv data wf selection).symm
      (generalCutOutputAtomEquiv data wf selection true atom).val) = pair.1.2 atom
    rw [← generalCutOutputAtomSumEquiv_inl, Equiv.symm_apply_apply]
    rfl

theorem outputState_wholeOf_false {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    generalCutOutputState data wf selection false (wholeOf data wf selection pair) = pair.2 := by
  apply Prod.ext
  · funext edge
    rw [generalCutOutputState_phase]
    change Sum.elim pair.1.1 pair.2.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
      (generalCutOutputEdgeEquiv data wf selection false edge).val) = pair.2.1 edge
    rw [← generalCutOutputEdgeSumEquiv_inr, Equiv.symm_apply_apply]
    rfl
  · funext atom
    rw [generalCutOutputState_time]
    change Sum.elim pair.1.2 pair.2.2 ((generalCutOutputAtomSumEquiv data wf selection).symm
      (generalCutOutputAtomEquiv data wf selection false atom).val) = pair.2.2 atom
    rw [← generalCutOutputAtomSumEquiv_inr, Equiv.symm_apply_apply]
    rfl

/-- Regular contact at one atom does not depend on its genuine presentation. -/
theorem allRegular_iff_of_presentations {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∀ atom, state ∈ (first atom).definition73RegularContactStateSet epsilon) ↔
      ∀ atom, state ∈ (second atom).definition73RegularContactStateSet epsilon :=
  forall_congr' fun atom => by
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      hpath (first atom) (second atom) epsilon]

/-- On the original affected-bond diagonals, an original state and its cut
reading satisfy the same regular-contact equations at every atom. -/
theorem originalState_regular_iff_of_diagonal
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal hp selection d state.1) (atom : data.incidence.Atom) :
    generalCutOriginalState hp ha selection state ∈
        (generalCutOriginalBranchPresentationFamily hp ha selection presentations
          atom).definition73RegularContactStateSet epsilon ↔
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  have pairs := generalCutOriginalBranchPresentation_phasePairs hp ha selection
    (presentations atom) state.1 diagonal
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq]
  simp only [generalCutOriginalBranchPresentationFamily, generalCutOriginalState]
  rw [pairs.1, pairs.2]
  rfl

/-- A whole-cut state is regular exactly when both actual outputs are. -/
theorem wholeRegular_iff_outputs
    (pW : (Whole).Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d (Whole)) :
    (∀ atom, state ∈ (pW atom).definition73RegularContactStateSet epsilon) ↔
      (∀ atom, generalCutOutputState data wf selection true state ∈
          (pA atom).definition73RegularContactStateSet epsilon) ∧
        ∀ atom, generalCutOutputState data wf selection false state ∈
          (pB atom).definition73RegularContactStateSet epsilon := by
  have read : ∀ (side : Bool)
      (p : (generalCutOutputData data wf selection side).incidence.Definition73AtomBranchPresentationFamily)
      (atom : (generalCutOutputData data wf selection side).incidence.Atom),
      generalCutOutputState data wf selection side state ∈
          (p atom).definition73RegularContactStateSet epsilon ↔
        state ∈ (pW ((generalCutOutputRealization data wf selection side).atomEquiv.symm
          atom).1).definition73RegularContactStateSet epsilon :=
    fun side p atom =>
      (generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
        (p atom) (pW _) state epsilon
  constructor
  · intro whole
    exact ⟨fun atom => (read true pA atom).mpr (whole _),
      fun atom => (read false pB atom).mpr (whole _)⟩
  · rintro ⟨free, fixed⟩ atom
    cases side : decide (atom ∈ selection) with
    | true =>
        have member := (generalCutOutput_atom_mem_iff data wf selection true atom).mpr side
        let r := generalCutOutputRealization data wf selection true
        have result := (read true pA (r.atomEquiv ⟨atom, member⟩)).mp (free _)
        have back : r.atomEquiv.symm (r.atomEquiv ⟨atom, member⟩) = ⟨atom, member⟩ :=
          Equiv.symm_apply_apply _ _
        rw [back] at result
        exact result
    | false =>
        have member := (generalCutOutput_atom_mem_iff data wf selection false atom).mpr side
        let r := generalCutOutputRealization data wf selection false
        have result := (read false pB (r.atomEquiv ⟨atom, member⟩)).mp (fixed _)
        have back : r.atomEquiv.symm (r.atomEquiv ⟨atom, member⟩) = ⟨atom, member⟩ :=
          Equiv.symm_apply_apply _ _
        rw [back] at result
        exact result


/-- With a full parent every whole-cut fixed edge is a NEW fixed copy. -/
theorem fixedEdge_new_of_full (full : data.IsFull) (edge : Definition73FixedEdge (Whole)) :
    ∃ (edgeClass : AffectedOriginalClass hp selection)
      (copy : AffectedFixedCopy hp ha selection edgeClass),
      generalCutFixedEdgeEquiv hp ha selection edge = Sum.inr ⟨edgeClass, copy⟩ := by
  rcases named : generalCutFixedEdgeEquiv hp ha selection edge with original | block
  · exact False.elim (((data.incidence.isFull_iff_no_fixedEnd).mp full original.val)
      ((data.incidence.mem_fixedEndEdges original.val).mp original.property))
  · exact ⟨block.1, block.2, rfl⟩

/-- A full parent's whole-cut fixed edges all lie in the fixed output, since
the free output of a full parent is full. -/
theorem fixedEdge_not_free (full : data.IsFull) (edge : Definition73FixedEdge (Whole)) :
    ¬ GeneralCutEdgeFree data wf selection edge.val := by
  intro free
  let child := (generalCutOutputEdgeEquiv data wf selection true).symm
    ⟨edge.val, decide_eq_true free⟩
  have read : (generalCutOutputEdgeEquiv data wf selection true child).val = edge.val := by
    simp only [child, Equiv.apply_symm_apply]
  have fixedChild : child ∈ (OutT).fixedEndEdges := by
    apply (generalCutOutputEdgeEquiv_fixed_iff data wf selection true child).mpr
    rw [read]
    exact edge.property
  exact ((OutT).isFull_iff_no_fixedEnd.mp
    (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf selection full) child)
    (((OutT).mem_fixedEndEdges child).mp fixedChild)

/-- The free anchor coordinate is the SAME whole-cut anchor edge. -/
theorem anchorFreeStar_whole_val (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutOutputEdgeEquiv data wf selection true
      (generalCutAnchorFreeStar data wf selection edgeClass).val).val =
      (generalCutAnchorWholeStar data wf selection edgeClass).val := by
  rw [← generalCutOutputStarSumEquiv_inl_val, generalCutAnchorFreeStar_whole]

/-- The whole-cut star edge labelled by the original anchor bond is the
actual whole-cut anchor. -/
theorem anchorWholeStar_eq_symm (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutStarEdgeEquiv hp ha selection).symm (originalAnchorStar hp ha selection edgeClass) =
      generalCutAnchorWholeStar data wf selection edgeClass := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  exact (generalCutAnchorWholeStar_original_label data wf selection edgeClass).symm

/-- The copied boundary at one fixed edge reads the anchor of its class. -/
theorem copiedBoundary_apply (full : data.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (edge : Definition73FixedEdge (OutF))
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass)
    (named : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inr ⟨edgeClass, copy⟩) :
    copiedBoundary data wf selection full d state edge =
      state.1 (generalCutAnchorFreeStar data wf selection edgeClass).val := by
  have edgeEq : generalCutOutputFixedEdge data wf selection false edge =
      (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨edgeClass, copy⟩) :=
    (Equiv.eq_symm_apply _).mpr named
  change generalCutFixedPhaseFromFree data wf selection d
      (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
      (definition73RestrictStarPhase d _ state.1)
      (generalCutOutputFixedEdge data wf selection false edge) = _
  rw [edgeEq, generalCutFixedPhaseFromFree_new]
  rfl

/-- **Definition 8.12 on a whole-cut state.** The new fixed copies agree with
their anchors exactly when the fixed output carries the copied boundary of
the free output. -/
theorem newFixedCopiesAgree_iff (full : data.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (Whole)) :
    NewFixedCopiesAgree hp ha selection d state.1 ↔
      ∀ edge : Definition73FixedEdge (OutF),
        (generalCutOutputState data wf selection false state).1 edge.val =
          copiedBoundary data wf selection full d
            (generalCutOutputState data wf selection true state) edge := by
  constructor
  · intro agree edge
    obtain ⟨edgeClass, copy, named⟩ := fixedEdge_new_of_full data wf selection full
      (generalCutOutputFixedEdge data wf selection false edge)
    rw [copiedBoundary_apply data wf selection full _ edge edgeClass copy named,
      generalCutOutputState_phase, generalCutOutputState_phase, anchorFreeStar_whole_val]
    have value := agree edgeClass copy
    rw [anchorWholeStar_eq_symm] at value
    have edgeEq : (generalCutOutputEdgeEquiv data wf selection false edge.val).val =
        ((generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨edgeClass, copy⟩)).val :=
      congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr named)
    rw [edgeEq]
    exact value
  · intro copied edgeClass copy
    let fixedWhole := (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨edgeClass, copy⟩)
    have notFree := fixedEdge_not_free data wf selection full fixedWhole
    let child := (generalCutOutputEdgeEquiv data wf selection false).symm
      ⟨fixedWhole.val, decide_eq_false notFree⟩
    have read : (generalCutOutputEdgeEquiv data wf selection false child).val = fixedWhole.val := by
      simp only [child, Equiv.apply_symm_apply]
    have childFixed : child ∈ (OutF).fixedEndEdges := by
      apply (generalCutOutputEdgeEquiv_fixed_iff data wf selection false child).mpr
      rw [read]
      exact fixedWhole.property
    let edge : Definition73FixedEdge (OutF) := ⟨child, childFixed⟩
    have named : generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wf selection false edge) = Sum.inr ⟨edgeClass, copy⟩ := by
      have same : generalCutOutputFixedEdge data wf selection false edge = fixedWhole :=
        Subtype.ext read
      rw [same, Equiv.apply_symm_apply]
    have value := copied edge
    rw [copiedBoundary_apply data wf selection full _ edge edgeClass copy named,
      generalCutOutputState_phase, generalCutOutputState_phase, anchorFreeStar_whole_val] at value
    rw [anchorWholeStar_eq_symm]
    change state.1 fixedWhole.val = _
    rw [← read]
    exact value

/-- **Forward correspondence.** An original regular state reads, through the
cut, as a free regular state and a fixed regular state carrying exactly the
copied boundary of that free state. -/
theorem original_regular_outputs (full : data.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (∀ atom, generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state) ∈
          (pA atom).definition73RegularContactStateSet epsilon) ∧
      (∀ atom, generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state) ∈
          (pB atom).definition73RegularContactStateSet epsilon) ∧
      ∀ edge : Definition73FixedEdge (OutF),
        (generalCutOutputState data wf selection false
            (generalCutOriginalState hp ha selection state)).1 edge.val =
          copiedBoundary data wf selection full d
            (generalCutOutputState data wf selection true
              (generalCutOriginalState hp ha selection state)) edge := by
  have diagonal := originalAffectedBondDiagonal_of_regularContact hp selection d
    presentations epsilon state regular
  have whole : ∀ atom, generalCutOriginalState hp ha selection state ∈
      (generalCutOriginalBranchPresentationFamily hp ha selection presentations
        atom).definition73RegularContactStateSet epsilon := fun atom =>
    (originalState_regular_iff_of_diagonal data wf selection presentations epsilon state
      diagonal atom).mpr (regular atom)
  obtain ⟨freeRegular, fixedRegular⟩ := (wholeRegular_iff_outputs data wf selection _ pA pB
    epsilon _).mp whole
  exact ⟨freeRegular, fixedRegular, (newFixedCopiesAgree_iff data wf selection full _).mp
    (newFixedCopiesAgree_reader hp ha selection d state.1)⟩

end Generic

/-! ## The omitted collision atom -/

section Site

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)

private theorem ne_fixed_of_star {N : RawIncidence} {edge : N.Edge}
    (star : edge ∈ N.starEdges) : N.edgeForm edge ≠ .nonemptyEnd .fixed := by
  rcases (N.mem_starEdges edge).mp star with form | form | form <;> rw [form] <;>
    exact fun same => by cases same

/-- A bond at the omitted collision atom becomes a fixed copy of the cut. -/
theorem site_bond_fixed (kind : data.incidence.atomKind site = .C)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    (Whole).edgeForm ((Whole).portEdge port) = .nonemptyEnd .fixed := by
  have member : data.incidence.portAtom port ∈ ({site} : Finset data.incidence.Atom) := by
    rw [atSite]
    exact Finset.mem_singleton_self site
  have kindAt : data.incidence.atomKind (data.incidence.portAtom port) = .C := by
    rw [atSite]
    exact kind
  have formIff := RawIncidence.p1218_currentCut_cPort_fixed_iff hp ha {site} member kindAt
  have intact := RawIncidence.p1218_currentCut_segmentIntact_on_remainder hp ha
    ({site} : Finset data.incidence.Atom) member
  dsimp only at formIff intact
  rw [Finset.compl_singleton] at formIff intact
  have broken : ¬ data.incidence.SegmentIntact {site} (data.incidence.portEdge port) := by
    intro intactOriginal
    let edge : data.incidence.BondEdge := ⟨data.incidence.portEdge port, bond⟩
    let lower := wf.linePathWellFormed.bondOrientation.portOnSide edge .bottom
    let upper := wf.linePathWellFormed.bondOrientation.portOnSide edge .top
    have lowerEdge : data.incidence.portEdge lower = data.incidence.portEdge port :=
      wf.linePathWellFormed.bondOrientation.portEdge_portOnSide edge .bottom
    have upperEdge : data.incidence.portEdge upper = data.incidence.portEdge port :=
      wf.linePathWellFormed.bondOrientation.portEdge_portOnSide edge .top
    have lowerSite : data.incidence.portAtom lower = site := by
      have member := data.incidence.portAtom_mem_segmentAtoms lower
      rw [lowerEdge] at member
      exact Finset.mem_singleton.mp (intactOriginal member)
    have upperSite : data.incidence.portAtom upper = site := by
      have member := data.incidence.portAtom_mem_segmentAtoms upper
      rw [upperEdge] at member
      exact Finset.mem_singleton.mp (intactOriginal member)
    have parent : data.incidence.Parent site site := by
      refine ⟨data.incidence.portEdge port, bond, ?_, ?_⟩
      · exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨lower, lowerSite, wf.linePathWellFormed.bondOrientation.portSide_portOnSide edge .bottom,
            lowerEdge⟩
      · exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨upper, upperSite, wf.linePathWellFormed.bondOrientation.portSide_portOnSide edge .top,
            upperEdge⟩
    exact ha site (Relation.TransGen.single parent)
  have cutForm := formIff.mpr (data.incidence.portForm_of_broken_cAtom broken kindAt)
  rw [RawIncidence.portForm_of_intact _ intact] at cutForm
  exact cutForm

/-- Every nonfixed whole-cut edge of an affected class lies in the free
output: the only omitted atom is a collision atom, whose bonds all become
fixed copies. -/
theorem affectedNonfixed_free (kind : data.incidence.atomKind site = .C)
    (block : Σ edgeClass : AffectedOriginalClass hp S, AffectedClassCutEdge hp ha S edgeClass)
    (nonfixed : (Whole).edgeForm (generalCutEdgeNaming hp ha S (Sum.inr block)) ≠
      .nonemptyEnd .fixed) :
    GeneralCutEdgeFree data wf S (generalCutEdgeNaming hp ha S (Sum.inr block)) := by
  intro port incident
  by_contra outside
  have atSite : data.incidence.portAtom port = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside
  by_cases bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · apply nonfixed
    rw [← incident]
    exact site_bond_fixed data wf site kind port atSite bond
  · have untouched : ¬ OriginalPortAffected hp S port := fun affected => bond affected.1
    have named := generalCutRaw_portEdge_untouched hp ha S port untouched
    change (generalCutRaw hp ha S).portEdge port = _ at incident
    rw [named] at incident
    exact Sum.inl_ne_inr ((generalCutEdgeNaming hp ha S).injective incident)

/-- Every original bond of an affected class is integrated in the FREE
output (its whole-cut star copy is a free edge). -/
theorem originalStarSide_affected (kind : data.incidence.atomKind site = .C)
    (edgeClass : AffectedOriginalClass hp S)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val)) :
    OriginalStarSide data wf S ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = true := by
  let localEdge := affectedBondNonfixedEquiv hp ha S edgeClass bond
  let whole : Definition73StarEdge (Whole) :=
    generalCutStarNamedEquiv hp ha S ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have label : generalCutStarEdgeEquiv hp ha S whole =
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ :=
    Subtype.ext (generalCutStarEdgeEquiv_affected_original hp ha S edgeClass bond)
  have free : GeneralCutEdgeFree data wf S whole.val :=
    affectedNonfixed_free data wf site kind ⟨edgeClass, localEdge.val⟩ (ne_fixed_of_star whole.property)
  have symmRead : (generalCutOutputOriginalStarSumEquiv data wf S).symm
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ =
        (generalCutOutputStarSumEquiv data wf S).symm whole := by
    apply (generalCutOutputOriginalStarSumEquiv data wf S).injective
    rw [Equiv.apply_symm_apply]
    exact label.symm.trans (congrArg (generalCutStarEdgeEquiv hp ha S)
      ((generalCutOutputStarSumEquiv data wf S).apply_symm_apply whole).symm)
  unfold OriginalStarSide
  rw [symmRead]
  rcases split : (generalCutOutputStarSumEquiv data wf S).symm whole with child | child
  · rfl
  · exfalso
    have back : generalCutOutputStarSumEquiv data wf S (Sum.inr child) = whole := by
      rw [← split, Equiv.apply_symm_apply]
    have read := generalCutOutputStarSumEquiv_inr_val data wf S child
    rw [back] at read
    have property := (generalCutOutputEdgeEquiv data wf S false child.val).property
    rw [← read] at property
    exact absurd free (of_decide_eq_false property)

/-- **Recovered diagonal.** For a free regular state, the original state
recovered from it and ANY fixed state is constant on every affected original
bond class: the free child keeps each such class in one native class. -/
theorem recovered_diagonal (kind : data.incidence.atomKind site = .C)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal hp S d (recoverOriginalCutPair data wf S d (free, fixed)).1 := by
  intro edgeClass first second
  have read : ∀ bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val),
      (recoverOriginalCutPair data wf S d (free, fixed)).1 bond.val.val =
        free.1 ((outputStarOriginalSubtypeEquiv data wf S true).symm
          ⟨⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩,
            originalStarSide_affected data wf site kind edgeClass bond⟩).val := by
    intro bond
    let star : Definition73StarEdge data.incidence :=
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩
    let child := (outputStarOriginalSubtypeEquiv data wf S true).symm
      ⟨star, originalStarSide_affected data wf site kind edgeClass bond⟩
    have childRead : (outputStarOriginalSubtypeEquiv data wf S true child).val = star := by
      simp only [child, Equiv.apply_symm_apply]
    have wholeRead : (generalCutStarEdgeEquiv hp ha S).symm star =
        generalCutOutputStarSumEquiv data wf S (Sum.inl child) := by
      rw [Equiv.symm_apply_eq]
      exact childRead.symm
    rw [recoverOriginalCutPair_eq_wholeOf]
    change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, fixed)).1 star.val = _
    rw [recoverOriginalPhases_star, wholeRead, generalCutOutputStarSumEquiv_inl_val]
    change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf S).symm
      (generalCutOutputEdgeEquiv data wf S true child.val).val) = free.1 child.val
    rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
    rfl
  rw [read first, read second]
  let segment := canonicalOriginalSegment hp edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment second.val).mp second.property
  have same : data.incidence.SameMaximalOvSegment first.val.val second.val.val :=
    data.incidence.sameMaximalOvSegment_trans
      (data.incidence.sameMaximalOvSegment_symm
        (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
      (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)
  have firstNonempty : data.incidence.edgeForm first.val.val ≠ .emptyEnd := by
    rw [first.val.property]
    exact fun equal => by cases equal
  have secondNonempty : data.incidence.edgeForm second.val.val ≠ .emptyEnd := by
    rw [second.val.property]
    exact fun equal => by cases equal
  have classes := ActualFreeChildClassPreservation.actual_free_child_same_class data wf S
    ⟨first.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl first.val.property)⟩
    ⟨second.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl second.val.property)⟩
    firstNonempty secondNonempty same
    (originalStarSide_affected data wf site kind edgeClass first)
    (originalStarSide_affected data wf site kind edgeClass second)
  exact (generalCutOutputData_wellFormed data wf S true).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pA epsilon free regular classes.2.2

/-- **Reverse correspondence.** A free regular state and a fixed regular state
carrying the copied boundary of the free state recover an original regular
state, whose cut reading is exactly the reassembled whole-cut state. -/
theorem recovered_regular (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (fixedRegular : ∀ atom, fixed ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (copied : ∀ edge : Definition73FixedEdge (OutF),
      fixed.1 edge.val = copiedBoundary data wf S full d free edge) :
    (∀ atom, recoverOriginalCutPair data wf S d (free, fixed) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) ∧
      generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, fixed)) =
        wholeOf data wf S (free, fixed) := by
  let whole := wholeOf data wf S (free, fixed)
  have freeRead : generalCutOutputState data wf S true whole = free :=
    outputState_wholeOf_true data wf S (free, fixed)
  have fixedRead : generalCutOutputState data wf S false whole = fixed :=
    outputState_wholeOf_false data wf S (free, fixed)
  have wholeRegular : ∀ atom, whole ∈
      (generalCutOriginalBranchPresentationFamily hp ha S presentations
        atom).definition73RegularContactStateSet epsilon := by
    apply (wholeRegular_iff_outputs data wf S _ pA pB epsilon whole).mpr
    rw [freeRead, fixedRead]
    exact ⟨freeRegular, fixedRegular⟩
  have agree : NewFixedCopiesAgree hp ha S d whole.1 := by
    apply (newFixedCopiesAgree_iff data wf S full whole).mpr
    rw [freeRead, fixedRead]
    exact copied
  have read : generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, fixed)) =
      whole := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    exact Prod.ext (generalCutPhaseReader_recover_of_agree hp ha S d whole.1 agree) rfl
  have diagonal := recovered_diagonal data wf site kind pA epsilon free fixed freeRegular
  refine ⟨fun atom => ?_, read⟩
  have iff := originalState_regular_iff_of_diagonal data wf S presentations epsilon _ diagonal atom
  rw [read] at iff
  exact iff.mp (wholeRegular atom)

end Site

/-! ## Ends of the omitted atom and inherited boundary ends -/

section SiteEnds

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)

/-- The fixed-output port of an original port at the omitted atom. -/
def sitePort (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (OutF).Port :=
  (generalCutOutputPortEquiv data wf S false).symm ⟨port, by rw [atSite]; simp⟩

theorem sitePort_read (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (generalCutOutputPortEquiv data wf S false (sitePort data wf site port atSite)).val = port := by
  simp only [sitePort, Equiv.apply_symm_apply]

theorem sitePort_edgeForm (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site) :
    (OutF).edgeForm ((OutF).portEdge (sitePort data wf site port atSite)) =
      (Whole).edgeForm ((Whole).portEdge port) := by
  obtain ⟨_, _, forms, _, _⟩ := RawIncidence.p1218_actual_output_literal_decoders data wf S false
  have read := forms (sitePort data wf site port atSite)
  rw [sitePort_read] at read
  exact read

theorem sitePort_side (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (OutF).portSide (sitePort data wf site port atSite) = data.incidence.portSide port := by
  obtain ⟨_, _, _, sides, _⟩ := RawIncidence.p1218_actual_output_literal_decoders data wf S false
  have read := sides (sitePort data wf site port atSite)
  rw [sitePort_read] at read
  exact read

/-- A nonempty end with a port on one side is an end on that side. -/
private theorem isEndOnSide_of_port {N : RawIncidence} {edge : N.Edge} {status : EndStatus}
    (form : N.edgeForm edge = .nonemptyEnd status) (port : N.Port) (incident : N.portEdge port = edge)
    (side : Side) (onSide : N.portSide port = side) : N.IsEndOnSide side edge := by
  apply (N.isEndOnSide_iff side edge).mpr
  refine ⟨?_, Or.inr ⟨port, (N.mem_portsOfEdge edge port).mpr incident, onSide⟩⟩
  rw [N.mem_endEdges, form]
  cases status
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The unique port of a nonempty end on one side lies on that side. -/
private theorem port_side_of_isEndOnSide {N : RawIncidence} (path : N.LinePathWellFormed)
    {edge : N.Edge} {status : EndStatus} (form : N.edgeForm edge = .nonemptyEnd status)
    (side : Side) (onSide : N.IsEndOnSide side edge) (port : N.Port)
    (incident : N.portEdge port = edge) : N.portSide port = side := by
  obtain ⟨_, empty | ⟨other, member, otherSide⟩⟩ := (N.isEndOnSide_iff side edge).mp onSide
  · rw [form] at empty
    cases empty
  · have same := N.nonemptyEnd_unique_port path form
      ((N.mem_portsOfEdge edge other).mp member) incident
    rw [← same]
    exact otherSide

/-- **Side of the omitted atom's bonds.** If the fixed ends of the fixed leaf
all lie on one side, every bond at the omitted collision atom is on it. -/
theorem site_bond_side (kind : data.incidence.atomKind site = .C) (side : Side)
    (sideShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔
      match side with
      | .bottom => (OutF).IsBottomEnd edge
      | .top => (OutF).IsTopEnd edge)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    data.incidence.portSide port = side := by
  have form : (OutF).edgeForm ((OutF).portEdge (sitePort data wf site port atSite)) =
      .nonemptyEnd .fixed := by
    rw [sitePort_edgeForm]
    exact site_bond_fixed data wf site kind port atSite bond
  have onSide := (sideShape ((OutF).portEdge (sitePort data wf site port atSite))).mp
    (((OutF).mem_fixedEndEdges _).mpr form)
  have path := (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
  rw [← sitePort_side data wf site port atSite]
  cases side with
  | bottom => exact port_side_of_isEndOnSide path form .bottom onSide _ rfl
  | top => exact port_side_of_isEndOnSide path form .top onSide _ rfl

/-- **No original end on the fixed side.** An original end at the omitted atom
would be a nonfixed end of the fixed leaf on its fixed side. -/
theorem site_end_side (full : data.IsFull) (side : Side)
    (sideShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔
      match side with
      | .bottom => (OutF).IsBottomEnd edge
      | .top => (OutF).IsTopEnd edge)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond) :
    data.incidence.portSide port ≠ side := by
  intro onSide
  have untouched : ¬ OriginalPortAffected hp S port := fun affected => notBond affected.1
  have wholeForm : (Whole).edgeForm ((Whole).portEdge port) =
      data.incidence.edgeForm (data.incidence.portEdge port) := by
    have read := generalCutRaw_untouched_edgeForm hp ha S ⟨data.incidence.portEdge port, untouched⟩
    rw [← generalCutRaw_portEdge_untouched hp ha S port untouched] at read
    exact read
  have notEmpty : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .emptyEnd := by
    intro empty
    have card := wf.linePathWellFormed.emptyEndArity _ empty
    have member : port ∈ data.incidence.portsOfEdge (data.incidence.portEdge port) :=
      (data.incidence.mem_portsOfEdge _ _).mpr rfl
    rw [Finset.card_eq_zero] at card
    rw [card] at member
    exact Finset.notMem_empty _ member
  have notFixed : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .nonemptyEnd .fixed :=
    (data.incidence.isFull_iff_no_fixedEnd).mp full _
  have freeEnd : data.incidence.edgeForm (data.incidence.portEdge port) = .nonemptyEnd .free := by
    cases form : data.incidence.edgeForm (data.incidence.portEdge port) with
    | bond => exact absurd form notBond
    | emptyEnd => exact absurd form notEmpty
    | nonemptyEnd status =>
        cases status with
        | free => rfl
        | fixed => exact absurd form notFixed
  have form : (OutF).edgeForm ((OutF).portEdge (sitePort data wf site port atSite)) =
      .nonemptyEnd .free := by
    rw [sitePort_edgeForm, wholeForm, freeEnd]
  have endOnSide := isEndOnSide_of_port form (sitePort data wf site port atSite) rfl side
    ((sitePort_side data wf site port atSite).trans onSide)
  have fixed : (OutF).portEdge (sitePort data wf site port atSite) ∈ (OutF).fixedEndEdges := by
    apply (sideShape _).mpr
    cases side with
    | bottom => exact endOnSide
    | top => exact endOnSide
  rw [(OutF).mem_fixedEndEdges, form] at fixed
  cases fixed

/-- A renamed original edge whose original ports avoid the omitted atom is
allocated to the free output. -/
theorem untouched_free (edge : UntouchedOriginalEdge hp S)
    (avoid : ∀ port : data.incidence.Port, data.incidence.portEdge port = edge.val →
      data.incidence.portAtom port ≠ site) :
    GeneralCutEdgeFree data wf S (generalCutEdgeNaming hp ha S (Sum.inl edge)) := by
  intro port incident
  by_cases affected : OriginalPortAffected hp S port
  · exfalso
    let edgeClass : AffectedOriginalClass hp S :=
      ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge port), affected.2⟩
    let localPort := affectedPortInCanonicalSegment hp S port affected
    have named := generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, localPort⟩
    change (generalCutRaw hp ha S).portEdge localPort.val = _ at incident
    rw [named] at incident
    exact Sum.inr_ne_inl ((generalCutEdgeNaming hp ha S).injective incident)
  · have named := generalCutRaw_portEdge_untouched hp ha S port affected
    change (generalCutRaw hp ha S).portEdge port = _ at incident
    rw [named] at incident
    have same := congrArg Subtype.val
      (Sum.inl_injective ((generalCutEdgeNaming hp ha S).injective incident))
    exact Finset.mem_erase.mpr ⟨avoid port same, Finset.mem_univ _⟩


/-- A nonempty end with a port is a nonempty end. -/
private theorem nonemptyEnd_of_end_port {N : RawIncidence} (path : N.LinePathWellFormed)
    {edge : N.Edge} (isEnd : edge ∈ N.endEdges) (port : N.Port)
    (incident : N.portEdge port = edge) :
    ∃ status, N.edgeForm edge = .nonemptyEnd status := by
  rcases (N.mem_endEdges edge).mp isEnd with form | form | form
  · exact ⟨_, form⟩
  · exact ⟨_, form⟩
  · exfalso
    have card := path.emptyEndArity _ form
    have member : port ∈ N.portsOfEdge edge := (N.mem_portsOfEdge _ _).mpr incident
    rw [Finset.card_eq_zero] at card
    rw [card] at member
    exact Finset.notMem_empty _ member

/- Two original opposite ports of one bond at selected atoms read the same
whole-cut edge: the existing selected-port fiber argument. -/
private theorem selected_original_edge_same_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (first last : M.Port)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ selection) (lastSelected : M.portAtom last ∈ selection)
    (same : M.portEdge first = M.portEdge last) :
    (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last := by
  let segment := M.maximalOvSegmentOf (M.portEdge first)
  have firstMember : M.portEdge first ∈ segment.val := M.mem_maximalOvSegmentOf _
  have lastMember : M.portEdge last ∈ segment.val := by
    rw [← same]
    exact firstMember
  have adjacent := (OriginalSelectedAdjacentPorts.original_opposite_ports_same_edge_iff_adjacent
    path acyclic segment first last firstMember lastMember firstSide lastSide).mp same
  apply (CanonicalSelectedCutPortFiber.selected_port_fiber_iff path acyclic selection segment
    first last firstMember lastMember firstSide lastSide firstSelected lastSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

/-- A free whole-cut BOTTOM end is an inherited original bottom end when the
omitted atom's bonds are all at its bottom ports. -/
theorem free_bottom_inherited
    (siteBond : ∀ port : data.incidence.Port, data.incidence.portAtom port = site →
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond →
      data.incidence.portSide port = .bottom)
    (edge : (Whole).Edge) (bottom : (Whole).IsBottomEnd edge)
    (free : GeneralCutEdgeFree data wf S edge) :
    ∃ original : data.incidence.BottomEnd,
      (generalCutBottomEndEmbedding hp ha S original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hp ha S).surjective edge
  · have originalBottom : data.incidence.IsBottomEnd untouched.val := by
      rw [data.incidence.isBottomEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw hp ha S).IsBottomEnd
        (generalCutEdgeNaming hp ha S (Sum.inl untouched)) at bottom
      rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at bottom
      exact bottom
    exact ⟨⟨untouched.val, originalBottom⟩, rfl⟩
  · obtain ⟨endMember, empty | ⟨port, member, portBottom⟩⟩ :=
      ((Whole).isBottomEnd_iff _).mp bottom
    · exact False.elim ((generalCutRaw_affected_not_empty hp ha S edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have selected := (generalCutEdgeFree_iff_of_port data wf S _ port incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber hp ha S edgeClass localEdge port).mp incident
      obtain ⟨bond, edgeRead⟩ := localPort.property
      have originalBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond := by
        rw [← samePort, edgeRead]
        exact bond.val.property
      let actualBond : data.incidence.BondEdge := ⟨data.incidence.portEdge port, originalBond⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide actualBond .top
      have otherSide : data.incidence.portSide other = .top :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond .top
      have otherEdge : data.incidence.portEdge other = data.incidence.portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond .top
      have otherBond : data.incidence.edgeForm (data.incidence.portEdge other) = .bond := by
        rw [otherEdge]
        exact originalBond
      have otherSelected : data.incidence.portAtom other ∈ S := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro atSite
        have impossible := (siteBond other atSite otherBond).symm.trans otherSide
        cases impossible
      change data.incidence.portSide port = .bottom at portBottom
      have otherIncident : (Whole).portEdge other =
          generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩) :=
        (selected_original_edge_same_cut hp ha S port other portBottom otherSide selected
          otherSelected otherEdge.symm).symm.trans incident
      have cutBond : (Whole).edgeForm
          (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩)) = .bond :=
        (generalCutData_wellFormed data wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, portBottom, incident⟩)
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherIncident⟩)
      have forms := ((Whole).mem_endEdges _).mp endMember
      rw [cutBond] at forms
      simp only [reduceCtorEq, or_self] at forms

/-- A free whole-cut TOP end is an inherited original top end when the
omitted atom's bonds are all at its top ports. -/
theorem free_top_inherited
    (siteBond : ∀ port : data.incidence.Port, data.incidence.portAtom port = site →
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond →
      data.incidence.portSide port = .top)
    (edge : (Whole).Edge) (top : (Whole).IsTopEnd edge)
    (free : GeneralCutEdgeFree data wf S edge) :
    ∃ original : data.incidence.TopEnd,
      (generalCutTopEndEmbedding hp ha S original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hp ha S).surjective edge
  · have originalTop : data.incidence.IsTopEnd untouched.val := by
      rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw hp ha S).IsTopEnd
        (generalCutEdgeNaming hp ha S (Sum.inl untouched)) at top
      rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at top
      exact top
    exact ⟨⟨untouched.val, originalTop⟩, rfl⟩
  · obtain ⟨endMember, empty | ⟨port, member, portTop⟩⟩ :=
      ((Whole).isTopEnd_iff _).mp top
    · exact False.elim ((generalCutRaw_affected_not_empty hp ha S edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have selected := (generalCutEdgeFree_iff_of_port data wf S _ port incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber hp ha S edgeClass localEdge port).mp incident
      obtain ⟨bond, edgeRead⟩ := localPort.property
      have originalBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond := by
        rw [← samePort, edgeRead]
        exact bond.val.property
      let actualBond : data.incidence.BondEdge := ⟨data.incidence.portEdge port, originalBond⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide actualBond .bottom
      have otherSide : data.incidence.portSide other = .bottom :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond .bottom
      have otherEdge : data.incidence.portEdge other = data.incidence.portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond .bottom
      have otherBond : data.incidence.edgeForm (data.incidence.portEdge other) = .bond := by
        rw [otherEdge]
        exact originalBond
      have otherSelected : data.incidence.portAtom other ∈ S := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro atSite
        have impossible := (siteBond other atSite otherBond).symm.trans otherSide
        cases impossible
      change data.incidence.portSide port = .top at portTop
      have otherIncident : (Whole).portEdge other =
          generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩) :=
        (selected_original_edge_same_cut hp ha S other port otherSide portTop otherSelected
          selected otherEdge).trans incident
      have cutBond : (Whole).edgeForm
          (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩)) = .bond :=
        (generalCutData_wellFormed data wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherIncident⟩)
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, portTop, incident⟩)
      have forms := ((Whole).mem_endEdges _).mp endMember
      rw [cutBond] at forms
      simp only [reduceCtorEq, or_self] at forms

/-- An original end avoiding the omitted atom is free after the cut. -/
theorem originalEnd_free (edge : ↥data.incidence.endEdges)
    (avoid : ∀ port : data.incidence.Port, data.incidence.portEdge port = edge.val →
      data.incidence.portAtom port ≠ site) :
    GeneralCutEdgeFree data wf S (generalCutRetainedEnd hp ha S edge) :=
  untouched_free data wf site (generalCutEndUntouched hp S edge) avoid

end SiteEnds


/-! ## Inherited boundary ends of the free output -/

section Inherited

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)

/-- The complete original state recovered from both outputs reads every
untouched original edge from the free output, when that edge is free. -/
theorem recover_untouched {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (edge : UntouchedOriginalEdge hp S) (child : (OutT).Edge)
    (read : (generalCutOutputEdgeEquiv data wf S true child).val =
      generalCutEdgeNaming hp ha S (Sum.inl edge)) :
    (recoverOriginalCutPair data wf S d (free, fixed)).1 edge.val = free.1 child := by
  have nonfixed : data.incidence.edgeForm edge.val ≠ .nonemptyEnd .fixed :=
    (data.incidence.isFull_iff_no_fixedEnd).mp full _
  have star : edge.val ∈ data.incidence.starEdges := by
    by_contra notStar
    exact nonfixed ((data.incidence.mem_fixedEndEdges _).mp
      ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge.val).mp notStar))
  rw [recoverOriginalCutPair_eq_wholeOf]
  change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, fixed)).1
    (⟨edge.val, star⟩ : Definition73StarEdge data.incidence).val = _
  rw [recoverOriginalPhases_star]
  have label : (generalCutStarEdgeEquiv hp ha S).symm ⟨edge.val, star⟩ =
      generalCutStarNamedEquiv hp ha S ⟨Sum.inl edge, nonfixed⟩ := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (generalCutStarEdgeEquiv_untouched hp ha S edge nonfixed).symm
  rw [label, generalCutStarNamedEquiv_val, ← read]
  change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf S).symm
    (generalCutOutputEdgeEquiv data wf S true child).val) = free.1 child
  rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
  rfl

/-- The free output reads every untouched original edge it contains from the
same original phase. -/
theorem freeOutput_untouched {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : UntouchedOriginalEdge hp S) (child : (OutT).Edge)
    (read : (generalCutOutputEdgeEquiv data wf S true child).val =
      generalCutEdgeNaming hp ha S (Sum.inl edge)) :
    (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1 child =
      state.1 edge.val := by
  rw [generalCutOutputState_phase, read]
  exact generalCutPhaseReader_named_untouched hp ha S d state.1 edge

theorem bottomEnd_avoid (full : data.IsFull)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (original : data.incidence.BottomEnd) (port : data.incidence.Port)
    (incident : data.incidence.portEdge port = original.val) :
    data.incidence.portAtom port ≠ site := by
  intro atSite
  have isEnd : original.val ∈ data.incidence.endEdges :=
    ((data.incidence.isBottomEnd_iff _).mp original.property).1
  have notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond := by
    rw [incident]
    intro bond
    rcases (data.incidence.mem_endEdges _).mp isEnd with form | form | form <;>
      rw [bond] at form <;> cases form
  have sideNot := site_end_side data wf site full .bottom bottomShape port atSite notBond
  obtain ⟨status, form⟩ := nonemptyEnd_of_end_port wf.linePathWellFormed isEnd port incident
  exact sideNot (port_side_of_isEndOnSide wf.linePathWellFormed form .bottom original.property
    port incident)

theorem bottomEnd_member (full : data.IsFull)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (original : data.incidence.BottomEnd) :
    (generalCutData data wf S).EdgeInMoleculeComponents (generalCutOutputComponents data wf S true)
      (generalCutBottomEndEmbedding hp ha S original).val :=
  (generalCutOutput_component_mem_iff data wf S true _).mpr (decide_eq_true
    (originalEnd_free data wf site
      ⟨original.val, ((data.incidence.isBottomEnd_iff _).mp original.property).1⟩
      (bottomEnd_avoid data wf site full bottomShape original)))

theorem bottomMap_bijective (full : data.IsFull)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (kind : data.incidence.atomKind site = .C) :
    Function.Bijective (fun original : data.incidence.BottomEnd =>
      (generalCutOutputRealization data wf S true).bottomEndEquiv
        ⟨generalCutBottomEndEmbedding hp ha S original,
          bottomEnd_member data wf site full bottomShape original⟩) := by
  constructor
  · intro first second same
    have whole := congrArg Subtype.val
      ((generalCutOutputRealization data wf S true).bottomEndEquiv.injective same)
    exact (generalCutBottomEndEmbedding hp ha S).injective whole
  · intro target
    let retained := (generalCutOutputRealization data wf S true).bottomEndEquiv.symm target
    have free : GeneralCutEdgeFree data wf S retained.val.val :=
      of_decide_eq_true ((generalCutOutput_component_mem_iff data wf S true
        retained.val.val).mp retained.property)
    obtain ⟨original, read⟩ := free_bottom_inherited data wf site
      (fun port atSite bond => site_bond_side data wf site kind .bottom bottomShape port atSite bond)
      retained.val.val retained.val.property free
    refine ⟨original, ?_⟩
    have same : (⟨generalCutBottomEndEmbedding hp ha S original,
        bottomEnd_member data wf site full bottomShape original⟩ :
          ComponentRestrictionBottomEnd (generalCutData data wf S)
            (generalCutOutputComponents data wf S true)) = retained :=
      Subtype.ext (Subtype.ext read)
    change (generalCutOutputRealization data wf S true).bottomEndEquiv _ = target
    rw [same]
    exact Equiv.apply_symm_apply _ _

/-- Original bottom ends are exactly the free output's bottom ends. -/
def bottomEquiv (full : data.IsFull)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (kind : data.incidence.atomKind site = .C) :
    data.incidence.BottomEnd ≃ (OutT).BottomEnd :=
  Equiv.ofBijective _ (bottomMap_bijective data wf site full bottomShape kind)

theorem bottomEquiv_read (full : data.IsFull)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (kind : data.incidence.atomKind site = .C) (original : data.incidence.BottomEnd) :
    (generalCutOutputEdgeEquiv data wf S true
      (bottomEquiv data wf site full bottomShape kind original).val).val =
      generalCutEdgeNaming hp ha S (Sum.inl (generalCutEndUntouched hp S
        ⟨original.val, ((data.incidence.isBottomEnd_iff _).mp original.property).1⟩)) := by
  have decoded := GeneralCutOutputBoundaryKernels.generalCutOutputBottomEndDecoder_edge data wf S true
    (bottomEquiv data wf site full bottomShape kind original)
  have inverse : GeneralCutOutputBoundaryKernels.generalCutOutputBottomEndDecoder data wf S true
      (bottomEquiv data wf site full bottomShape kind original) =
        generalCutBottomEndEmbedding hp ha S original := by
    unfold GeneralCutOutputBoundaryKernels.generalCutOutputBottomEndDecoder bottomEquiv
    rw [Equiv.ofBijective_apply, Equiv.symm_apply_apply]
  rw [inverse] at decoded
  exact decoded.symm

end Inherited

/-! ## Native fixed-side kernels when every fixed end lies on one side -/

/-- With every bottom end fixed, the retained fixed-bottom kernel is the raw
bottom-boundary kernel at the supplied fixed tuple (no complementary volume). -/
theorem retainedFixedBottomKernel_eq_raw_of_allFixed {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (allFixed : ∀ edge : M.BottomEnd, edge.1 ∈ M.fixedEndEdges) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M) :
    retainedFixedBottomKernel schedule presentations epsilon fixed =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon
        (fun edge => fixed ⟨edge, allFixed edge⟩) := by
  letI : IsEmpty (ComplementBottomEdge M) := ⟨fun edge => edge.2 (allFixed edge.1)⟩
  let other : ComplementBottomPhase d M := fun edge => isEmptyElim edge
  have volumeOther : (volume : Measure (ComplementBottomPhase d M)) =
      Measure.dirac other := Measure.volume_pi_eq_dirac other
  have splitBottom : bottomSplit d M (fun edge => fixed ⟨edge, allFixed edge⟩) = (fixed, other) := by
    apply Prod.ext
    · funext edge
      rfl
    · exact Subsingleton.elim _ _
  have assembled : (bottomSplit d M).symm (fixed, other) =
      fun edge => fixed ⟨edge, allFixed edge⟩ := by
    rw [← splitBottom]
    exact (bottomSplit d M).symm_apply_apply _
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ,
    volumeOther, lintegral_dirac, assembled]

/-- The bottom fixed-side leaf kernel at an all-bottom fixed tuple. -/
theorem fixedSideKernel_bottom_apply (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (allFixed : ∀ edge : target.incidence.BottomEnd, edge.1 ∈ target.incidence.fixedEndEdges)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf presentations .bottom d epsilon fixed =
      (canonicalSchedule twf).definition73RawBottomBoundaryKernel presentations epsilon
        (fun edge => fixed ⟨edge.val, allFixed edge⟩) := by
  unfold fixedSideKernel
  rw [Kernel.comap_apply]
  exact retainedFixedBottomKernel_eq_raw_of_allFixed (canonicalSchedule twf) presentations
    allFixed epsilon _

/-- The top fixed-side leaf kernel at an all-top fixed tuple is the backward
raw kernel at the lines' top ends read from that tuple. -/
theorem fixedSideKernel_top_apply (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ)
    (allFixed : ∀ edge : target.incidence.TopEnd, edge.1 ∈ target.incidence.fixedEndEdges)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf presentations .top d epsilon fixed =
      RegularJointBackwardAssembly.backwardRegularStateKernel (canonicalSchedule twf)
        twf.linePathWellFormed presentations epsilon
        (fun line => fixed ⟨(twf.linePathWellFormed.lineEnds.topEndOf line).val,
          allFixed (twf.linePathWellFormed.lineEnds.topEndOf line)⟩) := by
  unfold fixedSideKernel
  rw [Kernel.comap_apply]
  exact ActualTwoFixedTopSource.retainedFixedTopKernel_eq_backwardRegularStateKernel
    (canonicalSchedule twf) twf.linePathWellFormed presentations allFixed epsilon _


/-! ## The both-bottom C `{2}` leaf -/

section BottomLeaf

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)
local notation "awf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
local notation "bwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false

/-- The kept step kernel of the both-bottom C `{2}` leaf. -/
abbrev bottomLeafKernel (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :=
  recoveredStepKernel data wf S full d
    (fixedSideKernel (generalCutOutputData data wf S false) bwf (canonicalFamily bwf)
      .bottom d epsilon)

/-- **Dirac-level leaf identity at every original bottom tuple.** -/
theorem bottom_fiber (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    {d : ℕ} (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    (∫⁻ state, Q state ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel
        (canonicalFamily wf) epsilon bottom) =
      ∫⁻ free, ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free
        ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf) epsilon
          (fun edge => bottom ((bottomEquiv data wf site full bottomShape kind).symm edge)) := by
  let E := bottomEquiv data wf site full bottomShape kind
  have allFixed : ∀ edge : (OutF).BottomEnd, edge.1 ∈ (OutF).fixedEndEdges :=
    fun edge => (bottomShape edge.1).mpr edge.2
  have hStep : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free) :=
    hQ.lintegral_kernel
  have fixedTest : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      Measurable (fun fixed => Q (recoverOriginalCutPair data wf S d (free, fixed))) :=
    fun free => hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_const.prodMk measurable_id))
  have stepRead : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      (∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free) =
        ∫⁻ fixed, Q (recoverOriginalCutPair data wf S d (free, fixed))
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf) epsilon
            (fun edge => copiedBoundary data wf S full d free ⟨edge.val, allFixed edge⟩) := by
    intro free
    rw [lintegral_recoveredStepKernel data wf S full d _ free hQ,
      fixedSideKernel_bottom_apply _ bwf _ d epsilon allFixed]
  by_cases original : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := original
    obtain ⟨freeRegular, fixedRegular, copied⟩ := original_regular_outputs data wf S full
      (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily bwf) epsilon state hregular
    have freeBottom : definition73BottomEndPhaseRestriction
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1 =
          fun edge => bottom (E.symm edge) := by
      funext edge
      obtain ⟨originalEnd, rfl⟩ := E.surjective edge
      rw [Equiv.symm_apply_apply]
      change (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        (E originalEnd).val = bottom originalEnd
      rw [freeOutput_untouched data wf site state _ _
        (bottomEquiv_read data wf site full bottomShape kind originalEnd), ← hbottom]
      rfl
    have fixedBottom : definition73BottomEndPhaseRestriction
        (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1 =
          fun edge => copiedBoundary data wf S full d
            (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
            ⟨edge.val, allFixed edge⟩ := by
      funext edge
      exact copied ⟨edge.val, allFixed edge⟩
    rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        wf.linePathWellFormed (canonicalFamily wf) epsilon bottom state hbottom hregular,
      lintegral_dirac' _ hQ,
      (canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (awf).linePathWellFormed (canonicalFamily awf) epsilon _ _ freeBottom freeRegular,
      lintegral_dirac' _ hStep, stepRead,
      (canonicalSchedule bwf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (bwf).linePathWellFormed (canonicalFamily bwf) epsilon _ _ fixedBottom fixedRegular,
      lintegral_dirac' _ (fixedTest _)]
    exact congrArg Q (recoverOriginalCutPair_read data wf S d state).symm
  · rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        wf.linePathWellFormed (canonicalFamily wf) epsilon bottom original, lintegral_zero_measure]
    by_cases freeExists : ∃ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
        definition73BottomEndPhaseRestriction free.1 = (fun edge => bottom (E.symm edge)) ∧
          ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
    · obtain ⟨free, freeBottom, freeRegular⟩ := freeExists
      rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ free freeBottom freeRegular,
        lintegral_dirac' _ hStep, stepRead]
      by_cases fixedExists : ∃ fixed : Definition73AllEdgeRealAssociatedVariables d (OutF),
          definition73BottomEndPhaseRestriction fixed.1 =
            (fun edge => copiedBoundary data wf S full d free ⟨edge.val, allFixed edge⟩) ∧
          ∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨fixed, fixedBottom, fixedRegular⟩ := fixedExists
        have copied : ∀ edge : Definition73FixedEdge (OutF),
            fixed.1 edge.val = copiedBoundary data wf S full d free edge := by
          intro edge
          exact congrFun fixedBottom ⟨edge.val, (bottomShape edge.val).mp edge.property⟩
        obtain ⟨regular, _⟩ := recovered_regular data wf site full kind (canonicalFamily wf)
          (canonicalFamily awf) (canonicalFamily bwf) epsilon free fixed freeRegular
          fixedRegular copied
        apply original
        refine ⟨recoverOriginalCutPair data wf S d (free, fixed), ?_, regular⟩
        funext originalEnd
        change (recoverOriginalCutPair data wf S d (free, fixed)).1 originalEnd.val =
          bottom originalEnd
        have read := congrFun freeBottom (E originalEnd)
        rw [Equiv.symm_apply_apply] at read
        exact (recover_untouched data wf site full free fixed _ _
          (bottomEquiv_read data wf site full bottomShape kind originalEnd)).trans read
      · rw [(canonicalSchedule bwf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
            (bwf).linePathWellFormed (canonicalFamily bwf) epsilon _ fixedExists,
          lintegral_zero_measure]
    · rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ freeExists,
        lintegral_zero_measure]

/-- Relabelling the original bottom volume by the inherited bottom ends. -/
theorem measurePreserving_bottomRelabel (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (d : ℕ) :
    MeasurePreserving
      (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
        ((fun edge => bottom ((bottomEquiv data wf site full bottomShape kind).symm edge)) :
          Definition73BottomEndPhaseConfiguration d (OutT)))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))) := by
  have relabel := (measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => (volume : Measure (PhasePoint d)))
    (bottomEquiv data wf site full bottomShape kind).symm).symm
  convert relabel using 1
  all_goals rfl

/-- **The both-bottom source identity.** -/
theorem lintegral_actualSource_twoC_bottom (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (bottomShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsBottomEnd edge)
    (d : ℕ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
      ∫⁻ free, ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free
        ∂actualSource (generalCutOutputData data wf S true) awf d epsilon := by
  have hStep : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free) :=
    hQ.lintegral_kernel
  have hFiber : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d (OutT) =>
      ∫⁻ free, ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free
        ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
          epsilon bottom) :=
    hStep.lintegral_kernel
  unfold actualSource
  rw [RawIncidence.Definition73AtomLinearization.lintegral_definition73ScheduledRegularJointMeasure
      _ _ _ hQ,
    RawIncidence.Definition73AtomLinearization.lintegral_definition73ScheduledRegularJointMeasure
      _ _ _ hStep]
  calc _ = ∫⁻ bottom, (fun target : Definition73BottomEndPhaseConfiguration d (OutT) =>
          ∫⁻ free, ∫⁻ output, Q output ∂bottomLeafKernel data wf site full d epsilon free
            ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
              epsilon target)
          (fun edge => bottom ((bottomEquiv data wf site full bottomShape kind).symm edge))
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        lintegral_congr fun bottom =>
          bottom_fiber data wf site full kind bottomShape epsilon hQ bottom
    _ = _ := (measurePreserving_bottomRelabel data wf site full kind bottomShape d).lintegral_comp
        hFiber

/-- **The both-bottom C `{2}` leaf law** (new kind `KeptStep.twoC`, bottom). -/
theorem keptStepLaw_twoC_bottom (kind : data.incidence.atomKind site = .C)
    (shape : (OutF).PieceIsTwo Finset.univ Finset.univ)
    (sideShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔
      match Side.bottom with
      | .bottom => (OutF).IsBottomEnd edge
      | .top => (OutF).IsTopEnd edge) :
    KeptStepLaw (KeptStep.twoC (wf := wf) site kind shape .bottom sideShape) := by
  apply keptStepLaw_of_source
  intro full d _ epsilon _ Q hQ
  exact lintegral_actualSource_twoC_bottom data wf site full kind sideShape d epsilon hQ

end BottomLeaf


end

/-! ## The both-top C `{2}` leaf

The backward raw laws are indexed by particle LINES, whose native finite
enumeration is the one used by the existing backward assembly. -/

noncomputable section

section TopLeaf

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)
local notation "awf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
local notation "bwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false

theorem topEnd_avoid (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (original : data.incidence.TopEnd) (port : data.incidence.Port)
    (incident : data.incidence.portEdge port = original.val) :
    data.incidence.portAtom port ≠ site := by
  intro atSite
  have isEnd : original.val ∈ data.incidence.endEdges :=
    ((data.incidence.isTopEnd_iff _).mp original.property).1
  have notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond := by
    rw [incident]
    intro bond
    rcases (data.incidence.mem_endEdges _).mp isEnd with form | form | form <;>
      rw [bond] at form <;> cases form
  have sideNot := site_end_side data wf site full .top topShape port atSite notBond
  obtain ⟨status, form⟩ := nonemptyEnd_of_end_port wf.linePathWellFormed isEnd port incident
  exact sideNot (port_side_of_isEndOnSide wf.linePathWellFormed form .top original.property
    port incident)

theorem topEnd_member (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (original : data.incidence.TopEnd) :
    (generalCutData data wf S).EdgeInMoleculeComponents (generalCutOutputComponents data wf S true)
      (generalCutTopEndEmbedding hp ha S original).val :=
  (generalCutOutput_component_mem_iff data wf S true _).mpr (decide_eq_true
    (originalEnd_free data wf site
      ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩
      (topEnd_avoid data wf site full topShape original)))

theorem topMap_bijective (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (kind : data.incidence.atomKind site = .C) :
    Function.Bijective (fun original : data.incidence.TopEnd =>
      (generalCutOutputRealization data wf S true).topEndEquiv
        ⟨generalCutTopEndEmbedding hp ha S original,
          topEnd_member data wf site full topShape original⟩) := by
  constructor
  · intro first second same
    have whole := congrArg Subtype.val
      ((generalCutOutputRealization data wf S true).topEndEquiv.injective same)
    exact (generalCutTopEndEmbedding hp ha S).injective whole
  · intro target
    let retained := (generalCutOutputRealization data wf S true).topEndEquiv.symm target
    have free : GeneralCutEdgeFree data wf S retained.val.val :=
      of_decide_eq_true ((generalCutOutput_component_mem_iff data wf S true
        retained.val.val).mp retained.property)
    obtain ⟨original, read⟩ := free_top_inherited data wf site
      (fun port atSite bond => site_bond_side data wf site kind .top topShape port atSite bond)
      retained.val.val retained.val.property free
    refine ⟨original, ?_⟩
    have same : (⟨generalCutTopEndEmbedding hp ha S original,
        topEnd_member data wf site full topShape original⟩ :
          ComponentRestrictionTopEnd (generalCutData data wf S)
            (generalCutOutputComponents data wf S true)) = retained :=
      Subtype.ext (Subtype.ext read)
    change (generalCutOutputRealization data wf S true).topEndEquiv _ = target
    rw [same]
    exact Equiv.apply_symm_apply _ _

/-- Original top ends are exactly the free output's top ends. -/
def topEquiv (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (kind : data.incidence.atomKind site = .C) :
    data.incidence.TopEnd ≃ (OutT).TopEnd :=
  Equiv.ofBijective _ (topMap_bijective data wf site full topShape kind)

theorem topEquiv_read (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (kind : data.incidence.atomKind site = .C) (original : data.incidence.TopEnd) :
    (generalCutOutputEdgeEquiv data wf S true
      (topEquiv data wf site full topShape kind original).val).val =
      generalCutEdgeNaming hp ha S (Sum.inl (generalCutEndUntouched hp S
        ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩)) := by
  let realization := generalCutOutputRealization data wf S true
  have named := realization.topEndEquiv_edge
    ⟨generalCutTopEndEmbedding hp ha S original, topEnd_member data wf site full topShape original⟩
  have decoded := congrArg (fun target => (realization.edgeEquiv.symm target).val) named
  simp only [Equiv.symm_apply_apply] at decoded
  exact decoded

/-- Original lines are exactly the free output's lines, through their top ends. -/
def lineEquiv (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (kind : data.incidence.atomKind site = .C) :
    (OutT).Line ≃ data.incidence.Line :=
  (awf).lineEndWellFormed.lineEquivTopEnd.trans
    ((topEquiv data wf site full topShape kind).symm.trans
      wf.lineEndWellFormed.lineEquivTopEnd.symm)

theorem topEndOf_lineEquiv (full : data.IsFull)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (kind : data.incidence.atomKind site = .C) (line : (OutT).Line) :
    wf.linePathWellFormed.lineEnds.topEndOf (lineEquiv data wf site full topShape kind line) =
      (topEquiv data wf site full topShape kind).symm
        ((awf).linePathWellFormed.lineEnds.topEndOf line) := by
  change wf.lineEndWellFormed.topEndOf (data.incidence.lineOfEdge
    ((topEquiv data wf site full topShape kind).symm
      ((awf).lineEndWellFormed.topEndOf line)).1) = _
  rw [RawIncidence.LineEndWellFormed.topEndOf_lineOfEdge]

/-- The kept step kernel of the both-top C `{2}` leaf. -/
abbrev topLeafKernel (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :=
  recoveredStepKernel data wf S full d
    (fixedSideKernel (generalCutOutputData data wf S false) bwf (canonicalFamily bwf)
      .top d epsilon)

/-- **Dirac-level leaf identity at every original top tuple** (backward laws). -/
theorem top_fiber (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (top : Definition73LinePhaseConfiguration d data.incidence) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) wf.linePathWellFormed
        (canonicalFamily wf) epsilon top) =
      ∫⁻ free, ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free
        ∂backwardRegularStateKernel (canonicalSchedule awf) (awf).linePathWellFormed
          (canonicalFamily awf) epsilon
          (fun line => top (lineEquiv data wf site full topShape kind line)) := by
  have allFixed : ∀ edge : (OutF).TopEnd, edge.1 ∈ (OutF).fixedEndEdges :=
    fun edge => (topShape edge.1).mpr edge.2
  have hStep : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free) :=
    hQ.lintegral_kernel
  have fixedTest : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      Measurable (fun fixed => Q (recoverOriginalCutPair data wf S d (free, fixed))) :=
    fun free => hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_const.prodMk measurable_id))
  have stepRead : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      (∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free) =
        ∫⁻ fixed, Q (recoverOriginalCutPair data wf S d (free, fixed))
          ∂backwardRegularStateKernel (canonicalSchedule bwf) (bwf).linePathWellFormed
            (canonicalFamily bwf) epsilon
            (fun line => copiedBoundary data wf S full d free
              ⟨((bwf).linePathWellFormed.lineEnds.topEndOf line).val,
                allFixed ((bwf).linePathWellFormed.lineEnds.topEndOf line)⟩) := by
    intro free
    rw [lintegral_recoveredStepKernel data wf S full d _ free hQ,
      fixedSideKernel_top_apply _ bwf _ d epsilon allFixed]
  have lineRead : ∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (line : (OutT).Line),
      originalTopReader (awf).linePathWellFormed
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) line =
        originalTopReader wf.linePathWellFormed state (lineEquiv data wf site full topShape kind line) := by
    intro state line
    have back : topEquiv data wf site full topShape kind
        ((topEquiv data wf site full topShape kind).symm
          ((awf).linePathWellFormed.lineEnds.topEndOf line)) =
        (awf).linePathWellFormed.lineEnds.topEndOf line :=
      Equiv.apply_symm_apply _ _
    have freeRead := freeOutput_untouched data wf site state _ _
      (topEquiv_read data wf site full topShape kind
        ((topEquiv data wf site full topShape kind).symm
          ((awf).linePathWellFormed.lineEnds.topEndOf line)))
    rw [back] at freeRead
    change (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        ((awf).linePathWellFormed.lineEnds.topEndOf line).val =
      state.1 (wf.linePathWellFormed.lineEnds.topEndOf
        (lineEquiv data wf site full topShape kind line)).val
    rw [topEndOf_lineEquiv data wf site full topShape kind line]
    exact freeRead
  by_cases originalExists : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      originalTopReader wf.linePathWellFormed state = top ∧
        ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, htop, hregular⟩ := originalExists
    obtain ⟨freeRegular, fixedRegular, copied⟩ := original_regular_outputs data wf S full
      (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily bwf) epsilon state hregular
    have freeTop : originalTopReader (awf).linePathWellFormed
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
          fun line => top (lineEquiv data wf site full topShape kind line) := by
      funext line
      rw [lineRead, htop]
    have fixedTop : originalTopReader (bwf).linePathWellFormed
        (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) =
          fun line => copiedBoundary data wf S full d
            (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
            ⟨((bwf).linePathWellFormed.lineEnds.topEndOf line).val,
              allFixed ((bwf).linePathWellFormed.lineEnds.topEndOf line)⟩ := by
      funext line
      exact copied ⟨_, allFixed ((bwf).linePathWellFormed.lineEnds.topEndOf line)⟩
    rw [← htop, backwardRegularStateKernel_at_contact_state (canonicalSchedule wf)
        wf.linePathWellFormed (canonicalFamily wf) he state hregular,
      lintegral_dirac' _ hQ, htop, ← freeTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule awf)
        (awf).linePathWellFormed (canonicalFamily awf) he _ freeRegular,
      lintegral_dirac' _ hStep, stepRead, ← fixedTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule bwf)
        (bwf).linePathWellFormed (canonicalFamily bwf) he _ fixedRegular,
      lintegral_dirac' _ (fixedTest _)]
    exact congrArg Q (recoverOriginalCutPair_read data wf S d state).symm
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule wf)
        wf.linePathWellFormed (canonicalFamily wf) he top originalExists, lintegral_zero_measure]
    by_cases freeExists : ∃ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
        originalTopReader (awf).linePathWellFormed free =
          (fun line => top (lineEquiv data wf site full topShape kind line)) ∧
          ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
    · obtain ⟨free, freeTop, freeRegular⟩ := freeExists
      rw [← freeTop, backwardRegularStateKernel_at_contact_state (canonicalSchedule awf)
          (awf).linePathWellFormed (canonicalFamily awf) he _ freeRegular,
        lintegral_dirac' _ hStep, stepRead]
      by_cases fixedExists : ∃ fixed : Definition73AllEdgeRealAssociatedVariables d (OutF),
          originalTopReader (bwf).linePathWellFormed fixed =
            (fun line => copiedBoundary data wf S full d free
              ⟨((bwf).linePathWellFormed.lineEnds.topEndOf line).val,
                allFixed ((bwf).linePathWellFormed.lineEnds.topEndOf line)⟩) ∧
          ∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨fixed, fixedTop, fixedRegular⟩ := fixedExists
        have copied : ∀ edge : Definition73FixedEdge (OutF),
            fixed.1 edge.val = copiedBoundary data wf S full d free edge := by
          intro edge
          let topEdge : (OutF).TopEnd := ⟨edge.val, (topShape edge.val).mp edge.property⟩
          have read := congrFun fixedTop ((OutF).lineOfEdge edge.val)
          have endRead : (bwf).linePathWellFormed.lineEnds.topEndOf ((OutF).lineOfEdge edge.val) =
              topEdge :=
            RawIncidence.LineEndWellFormed.topEndOf_lineOfEdge _ topEdge
          change fixed.1 ((bwf).linePathWellFormed.lineEnds.topEndOf
              ((OutF).lineOfEdge edge.val)).val =
            copiedBoundary data wf S full d free
              ⟨((bwf).linePathWellFormed.lineEnds.topEndOf ((OutF).lineOfEdge edge.val)).val,
                allFixed _⟩ at read
          rw [endRead] at read
          exact read
        obtain ⟨regular, _⟩ := recovered_regular data wf site full kind (canonicalFamily wf)
          (canonicalFamily awf) (canonicalFamily bwf) epsilon free fixed freeRegular
          fixedRegular copied
        apply originalExists
        refine ⟨recoverOriginalCutPair data wf S d (free, fixed), ?_, regular⟩
        funext line
        let original := wf.linePathWellFormed.lineEnds.topEndOf line
        let freeLine := (lineEquiv data wf site full topShape kind).symm line
        have lineBack : lineEquiv data wf site full topShape kind freeLine = line :=
          Equiv.apply_symm_apply _ _
        have endRead : (awf).linePathWellFormed.lineEnds.topEndOf freeLine =
            topEquiv data wf site full topShape kind original := by
          have same := topEndOf_lineEquiv data wf site full topShape kind freeLine
          rw [lineBack] at same
          change _ = topEquiv data wf site full topShape kind
            (wf.linePathWellFormed.lineEnds.topEndOf line)
          rw [same, Equiv.apply_symm_apply]
        have read := congrFun freeTop freeLine
        rw [lineBack] at read
        change free.1 ((awf).linePathWellFormed.lineEnds.topEndOf freeLine).val = top line at read
        rw [endRead] at read
        exact (recover_untouched data wf site full free fixed _ _
          (topEquiv_read data wf site full topShape kind original)).trans read
      · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule bwf)
            (bwf).linePathWellFormed (canonicalFamily bwf) he _ fixedExists,
          lintegral_zero_measure]
    · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule awf)
          (awf).linePathWellFormed (canonicalFamily awf) he _ freeExists,
        lintegral_zero_measure]

/-- Relabelling the original top-line volume by the inherited lines. -/
theorem measurePreserving_topRelabel (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    (d : ℕ) :
    MeasurePreserving
      (fun top : Definition73LinePhaseConfiguration d data.incidence =>
        ((fun line => top (lineEquiv data wf site full topShape kind line)) :
          Definition73LinePhaseConfiguration d (OutT)))
      (volume : Measure (Definition73LinePhaseConfiguration d data.incidence))
      (volume : Measure (Definition73LinePhaseConfiguration d (OutT))) := by
  have relabel := (measurePreserving_piCongrLeft
    (fun _ : data.incidence.Line => (volume : Measure (PhasePoint d)))
    (lineEquiv data wf site full topShape kind)).symm
  convert relabel using 1
  all_goals rfl

/-- **The both-top source identity.** -/
theorem lintegral_actualSource_twoC_top (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (topShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔ (OutF).IsTopEnd edge)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
      ∫⁻ free, ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free
        ∂actualSource (generalCutOutputData data wf S true) awf d epsilon := by
  have hStep : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free) :=
    hQ.lintegral_kernel
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf)
    (awf).linePathWellFormed (canonicalFamily awf) epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule wf)
    wf.linePathWellFormed (canonicalFamily wf) epsilon
  have hFiber : Measurable (fun top : Definition73LinePhaseConfiguration d (OutT) =>
      ∫⁻ free, ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free
        ∂backwardRegularStateKernel (canonicalSchedule awf) (awf).linePathWellFormed
          (canonicalFamily awf) epsilon top) :=
    hStep.lintegral_kernel
  unfold actualSource
  rw [regularJointMeasure_eq_backwardRegularStateKernel_comp (canonicalSchedule wf)
      wf.linePathWellFormed (canonicalFamily wf) hd he,
    regularJointMeasure_eq_backwardRegularStateKernel_comp (canonicalSchedule awf)
      (awf).linePathWellFormed (canonicalFamily awf) hd he,
    Measure.lintegral_bind (Kernel.aemeasurable _) hQ.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hStep.aemeasurable]
  calc _ = ∫⁻ top, (fun target : Definition73LinePhaseConfiguration d (OutT) =>
          ∫⁻ free, ∫⁻ output, Q output ∂topLeafKernel data wf site full d epsilon free
            ∂backwardRegularStateKernel (canonicalSchedule awf) (awf).linePathWellFormed
              (canonicalFamily awf) epsilon target)
          (fun line => top (lineEquiv data wf site full topShape kind line))
          ∂(volume : Measure (Definition73LinePhaseConfiguration d data.incidence)) :=
        lintegral_congr fun top => top_fiber data wf site full kind topShape he hQ top
    _ = _ := (measurePreserving_topRelabel data wf site full kind topShape d).lintegral_comp hFiber

/-- **The both-top C `{2}` leaf law** (new kind `KeptStep.twoC`, top). -/
theorem keptStepLaw_twoC_top (kind : data.incidence.atomKind site = .C)
    (shape : (OutF).PieceIsTwo Finset.univ Finset.univ)
    (sideShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔
      match Side.top with
      | .bottom => (OutF).IsBottomEnd edge
      | .top => (OutF).IsTopEnd edge) :
    KeptStepLaw (KeptStep.twoC (wf := wf) site kind shape .top sideShape) := by
  apply keptStepLaw_of_source
  intro full d hd epsilon he Q hQ
  exact lintegral_actualSource_twoC_top data wf site full kind sideShape hd he hQ

/-- **The C `{2}` leaf law** for both orientations. -/
theorem keptStepLaw_twoC (kind : data.incidence.atomKind site = .C)
    (shape : (OutF).PieceIsTwo Finset.univ Finset.univ) (side : Side)
    (sideShape : ∀ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ↔
      match side with
      | .bottom => (OutF).IsBottomEnd edge
      | .top => (OutF).IsTopEnd edge) :
    KeptStepLaw (KeptStep.twoC (wf := wf) site kind shape side sideShape) := by
  cases side with
  | bottom => exact keptStepLaw_twoC_bottom data wf site kind shape sideShape
  | top => exact keptStepLaw_twoC_top data wf site kind shape sideShape

end TopLeaf

end

end Boltzmann.Molecule.MixedFixedRootComposition
