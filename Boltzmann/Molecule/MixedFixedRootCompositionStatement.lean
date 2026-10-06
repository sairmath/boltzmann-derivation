module

public import Boltzmann.Molecule.ActualMixedSelectedSource

/-!
# Every-fixed-root mixed C/O cut composition: statement

Locked arXiv:2408.07818v3, Section 8: Definitions 8.3 (cutting), 8.12
(transformation of associated variables), 8.16 and (8.7) (ordering of final
components), Propositions 8.13, 8.14 and 8.18, Remark 8.15 (printed p. 73),
and the proof of Proposition 9.3 on printed p. 78, where a two-atom integral
is evaluated as `I_{n1} ∘ I_{n2}` after cutting one atom as free.

A *co-spine* is an actual `CutTree` of a FULL molecule in which every cut
keeps its free output for further cutting and makes its fixed output a leaf.
Every intermediate source is therefore full (`generalCutOutput_free_isFull`),
so only the native kernels of the fixed leaves are needed: no native law of
a molecule with fixed ends on both sides (Remark 8.15) is ever formed.
Each fixed leaf is integrated at EVERY value of its Definition 8.12 copied
boundary, read from the complete free state; the boundary values are copies
of earlier variables and may lie on Lebesgue-null sets, so the leaves use
the independently constructed native kernels, defined at every tuple.

Leaf kinds (`KeptStep`): the four existing co-singleton native steps
(normal O `{3}`, same-side O `{2}`, top/bottom O `{2}`, normal C `{3}`), and
two new kinds: a C `{2}` whose two fixed ends lie on one side, and a cut
meeting no original maximal ov-segment on both sides (a disjoint piece). Normal `{3}` nodes may instead be *selected*:
their time, normal and partner velocity become independent angular
variables, as in the existing selected skeleton, for the joint deferral
(9.66).

This file contains definitions and the target statement only. Nothing is
proved about the source here: `MixedFixedRootCompositionStatement` is the
proposition to be proved; it is not assumed anywhere. Not claimed: any
statement for sources with fixed roots (Section 14.3, Stage B), any cut tree
that is not a co-spine, the reconstruction of a co-spine from a legal
operation word, or any quantitative bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart GeneralCutRawStateRecovery
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-! ## Native leaf kernels at their copied boundaries -/

/-- The Definition 8.12 copied boundary of the fixed output, read from the
complete free-output state of a FULL parent. -/
def copiedBoundary (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence :=
  generalCutOutputFixedParameters data wf selection d false
    (generalCutAnchoredParameters data wf selection d
      (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
      (definition73RestrictStarPhase d _ state.1, state.2))

theorem measurable_copiedBoundary (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ) :
    Measurable (copiedBoundary data wf selection full d) :=
  (measurable_generalCutOutputFixedParameters data wf selection d false).comp
    ((measurable_generalCutAnchoredParameters data wf selection d
      (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)).comp
      (((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk
        measurable_snd))

/-- Integrate a native kernel of the fixed output at its copied boundary, then
recover the complete parent state from both outputs (Definition 8.12). -/
def recoveredStepKernel (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence)) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  ((Kernel.id : Kernel
    (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)).prod
    (native.comap (copiedBoundary data wf selection full d)
      (measurable_copiedBoundary data wf selection full d))).map
    (recoverOriginalCutPair data wf selection d)

instance isSFiniteKernel_recoveredStepKernel (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence))
    [IsSFiniteKernel native] :
    IsSFiniteKernel (recoveredStepKernel data wf selection full d native) := by
  unfold recoveredStepKernel
  infer_instance

/-- The step integral is the native integral at the copied boundary of the
SAME free state, with the complete parent state recovered before `Q`. -/
theorem lintegral_recoveredStepKernel (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence))
    [IsSFiniteKernel native]
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ output, Q output ∂recoveredStepKernel data wf selection full d native state) =
      ∫⁻ child, Q (recoverOriginalCutPair data wf selection d (state, child))
        ∂native (copiedBoundary data wf selection full d state) := by
  unfold recoveredStepKernel
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair data wf selection d) state hQ]
  exact Kernel.lintegral_id_prod
    (hQ.comp (measurable_recoverOriginalCutPair data wf selection d)) _ state

/-- The retained native law of a fixed output whose fixed ends all lie on
one side: retained-bottom or retained-top, at the complete fixed tuple. -/
def fixedSideKernel (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (side : Side) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
  match side with
  | .bottom => (retainedFixedBottomKernel (d := d) (canonicalSchedule twf)
      presentations epsilon).comap
      (fun (fixed : Definition73FixedPhaseConfiguration d target.incidence)
        (edge : FixedBottomEdge target.incidence) => fixed ⟨edge.1.val, edge.property⟩)
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  | .top => (retainedFixedTopKernel (d := d) (canonicalSchedule twf) twf.linePathWellFormed
      presentations epsilon).comap
      (fun (fixed : Definition73FixedPhaseConfiguration d target.incidence)
        (edge : FixedTopEdge target.incidence) => fixed ⟨edge.1.val, edge.property⟩)
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

instance isSFiniteKernel_fixedSideKernel (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (side : Side) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (fixedSideKernel target twf presentations side d epsilon) := by
  cases side with
  | bottom =>
      letI := isSFiniteKernel_retainedFixedBottomKernel (d := d)
        (canonicalSchedule twf) presentations epsilon
      unfold fixedSideKernel
      infer_instance
  | top =>
      letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
        (canonicalSchedule twf) twf.linePathWellFormed presentations epsilon
      unfold fixedSideKernel
      infer_instance

/-- A fixed output without fixed ends is integrated against its own full
regular source, independently of the (empty) boundary. -/
def isolatedKernel (target : MoleculeData) (twf : target.WellFormed) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
  Kernel.const _ (actualSource target twf d epsilon)

instance isSFiniteKernel_isolatedKernel (target : MoleculeData) (twf : target.WellFormed)
    (d : ℕ) (epsilon : ℝ) : IsSFiniteKernel (isolatedKernel target twf d epsilon) := by
  letI : SFinite (actualSource target twf d epsilon) :=
    (canonicalSchedule twf).sFinite_definition73ScheduledRegularJointMeasure
      (canonicalFamily twf) epsilon
  unfold isolatedKernel
  infer_instance

/-! ## Kept co-singleton and isolated leaf kinds -/

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- Geometric certificate of one kept leaf. Each constructor records only
the literal shape and orientation data; no analytic law is a field. -/
inductive KeptStep (data : MoleculeData) (wf : data.WellFormed) :
    Finset data.incidence.Atom → Type
  /-- Existing normal O `{3}` co-singleton leaf. -/
  | normalThree {target : MoleculeData} (deletion : ODeletion data target)
      (shape : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
      KeptStep data wf (Finset.univ.erase deletion.site.atom)
  /-- Existing O `{2}` leaf whose fixed ends are exactly its bottom (or top) ends. -/
  | sameSideTwo {target : MoleculeData} (deletion : ODeletion data target)
      (shape : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ)
      (sameSide :
        (∀ edge : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
          edge ∈ (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
          (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
        (∀ edge : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
          edge ∈ (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
          (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge)) :
      KeptStep data wf (Finset.univ.erase deletion.site.atom)
  /-- Existing O `{2}` leaf with one top and one bottom fixed end. -/
  | mixedTwo {target : MoleculeData} (deletion : ODeletion data target)
      (shape : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ)
      (upper lower : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.Port)
      (upperSide : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portSide
        upper = .top)
      (lowerSide : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portSide
        lower = .bottom)
      (upperFixed : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
        ((Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
          .nonemptyEnd .fixed)
      (lowerFixed : (Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
        ((Out data wf (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
          .nonemptyEnd .fixed) :
      KeptStep data wf (Finset.univ.erase deletion.site.atom)
  /-- Existing normal C `{3}` leaf with its top-first or bottom-last schedule. -/
  | normalC (site : data.incidence.Atom) (kind : data.incidence.atomKind site = .C)
      (shape : (Out data wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) :
      KeptStep data wf (Finset.univ.erase site)
  /-- New: C `{2}` leaf whose two fixed ends are both bottom or both top. -/
  | twoC (site : data.incidence.Atom) (kind : data.incidence.atomKind site = .C)
      (shape : (Out data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
        Finset.univ Finset.univ)
      (side : Side)
      (sideShape : ∀ edge : (Out data wf (Finset.univ.erase site) false).incidence.Edge,
        edge ∈ (Out data wf (Finset.univ.erase site) false).incidence.fixedEndEdges ↔
          match side with
          | .bottom => (Out data wf (Finset.univ.erase site) false).incidence.IsBottomEnd edge
          | .top => (Out data wf (Finset.univ.erase site) false).incidence.IsTopEnd edge) :
      KeptStep data wf (Finset.univ.erase site)
  /-- New: a cut meeting no original maximal ov-segment on both sides, so
  that the fixed output receives no copied end (a disjoint piece). -/
  | isolated (selection : Finset data.incidence.Atom)
      (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
        wf.linePathWellFormed selection)) :
      KeptStep data wf selection

/-- The kept step kernel: the existing step kernels for the existing kinds,
and the recovered native leaf law for the two new kinds. -/
def KeptStep.kernel {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  match step with
  | .normalThree deletion shape => normalStepKernel deletion full shape d epsilon
  | .sameSideTwo deletion shape sameSide => sameSideStepKernel deletion full shape sameSide d epsilon
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      mixedStepKernel deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
        d epsilon
  | .normalC site kind shape geometry =>
      ActualNormalCRecoveredStep.stepKernel data wf site full kind shape geometry d epsilon
  | .twoC site _kind _shape side _sideShape =>
      recoveredStepKernel data wf (Finset.univ.erase site) full d
        (fixedSideKernel (Out data wf (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
          (canonicalFamily (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
          side d epsilon)
  | .isolated selection _unaffected =>
      recoveredStepKernel data wf selection full d
        (isolatedKernel (Out data wf selection false)
          (generalCutOutputData_wellFormed data wf selection false) d epsilon)

instance isSFiniteKernel_keptStepKernel {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (step.kernel full d epsilon) := by
  cases step with
  | normalThree deletion shape =>
      exact sFinite_normalStepKernel deletion full shape d epsilon
  | sameSideTwo deletion shape sameSide =>
      exact sFinite_sameSideStepKernel deletion full shape sameSide d epsilon
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact sFinite_mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon
  | normalC site kind shape geometry =>
      exact ActualNormalCRecoveredStep.isSFiniteKernel_stepKernel data wf site full kind shape
        geometry d epsilon
  | twoC site kind shape side sideShape =>
      dsimp only [KeptStep.kernel]
      infer_instance
  | isolated selection unaffected =>
      dsimp only [KeptStep.kernel]
      infer_instance

/-! ## Co-spines -/

/-- A co-spine on an EXISTING actual cut tree: every fixed output is a leaf
and the free output continues. Only geometry is recorded. -/
inductive CoSpine : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : CoSpine (.leaf data wf)
  | kept {data : MoleculeData} {wf : data.WellFormed}
      (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection)
      (free : CutTree (Out data wf selection true)
        (generalCutOutputData_wellFormed data wf selection true))
      (next : CoSpine free) :
      CoSpine (CutTree.cut (data := data) (wellFormed := wf) selection free
        (.leaf _ (generalCutOutputData_wellFormed data wf selection false)))
  | normalSelect {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ)
      (free : CutTree
        (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : CoSpine free) :
      CoSpine (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | collisionSelect {source : MoleculeData} (wf : source.WellFormed)
      (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
      (shape : (Out source wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (free : CutTree (Out source wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true))
      (next : CoSpine free) :
      CoSpine (CutTree.cut (data := source) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false)))

/-- Selected O nodes record one old free edge; selected C nodes record their
top-first or bottom-last geometry. Kept nodes add no choice. -/
def Choices {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => Choices next
  | .normalSelect deletion _ _ next =>
      (Out _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence.Edge ×
        Choices next
  | @CoSpine.collisionSelect source _ site _ _ _ next =>
      ActualMixedNormalAngularPrefix.CGeometry source site × Choices next

/-- O incoming orientations of the selected O nodes. -/
def Orientations {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => Orientations next
  | .normalSelect _ _ _ next => Bool × Orientations next
  | .collisionSelect _ _ _ _ _ next => Orientations next

/-- Literal incoming-pair readback at the selected O nodes (geometry only). -/
def IncomingWitness {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (choices : Choices spine) (orientations : Orientations spine) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ _ _ next => IncomingWitness next choices orientations
  | .normalSelect deletion _ _ next =>
      (∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d
          (Out _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence)
        (theta : AngularVariables d),
        let phase : PhasePoint d :=
          ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
            epsilon • (theta.2.1 : Velocity d), theta.2.2)
        (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1 =
          if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) ∧
        IncomingWitness next choices.2 orientations.2
  | .collisionSelect _ _ _ _ _ next => IncomingWitness next choices.2 orientations

/-- Independent angular variables of the selected nodes. -/
@[reducible] def Angles {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (d : ℕ) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => Angles next d
  | .normalSelect _ _ _ next => AngularVariables d × Angles next d
  | .collisionSelect _ _ _ _ _ next => AngularVariables d × Angles next d

@[reducible] def angleSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) :
    MeasurableSpace (Angles spine d) :=
  match spine with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .kept _ _ _ next => angleSpace next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)

@[reducible] instance measurableSpaceAngles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) :
    MeasurableSpace (Angles spine d) := angleSpace spine d

/-- Only selected nodes contribute an independent angular measure. -/
def selectedAngleMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) : Measure (Angles spine d) :=
  match spine with
  | .leaf _ _ => Measure.dirac PUnit.unit
  | .kept _ _ _ next => selectedAngleMeasure next d
  | .normalSelect _ _ _ next => (angularMeasure d).prod (selectedAngleMeasure next d)
  | .collisionSelect _ _ _ _ _ next => (angularMeasure d).prod (selectedAngleMeasure next d)

instance sFinite_selectedAngleMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (d : ℕ) :
    SFinite (selectedAngleMeasure spine d) := by
  induction spine with
  | leaf _ _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | kept _ _ _ next ih => exact ih
  | normalSelect deletion shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasure next d))
      infer_instance
  | collisionSelect path site kind shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasure next d))
      infer_instance

/-- The co-spine integral: the base full source with its own epsilon
factor; every kept leaf integrated by its native kernel at the CURRENT free
state with the leaf's own epsilon factor; every selected leaf contributing
one flux and the complete restored state. -/
def coSpineIntegral {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree)
    (choices : Choices spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles spine d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match spine with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, Q state ∂actualSource data wf d epsilon
  | .kept selection step _free next =>
      coSpineIntegral next choices (generalCutOutput_free_isFull _ wf selection full)
        d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, Q output ∂step.kernel full d epsilon state)
  | .normalSelect deletion _shape _free next =>
      coSpineIntegral next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | .collisionSelect path site kind shape _free next =>
      coSpineIntegral next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun state => ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            state theta.1 *
          Q (ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon state theta.1))

/-! ## The target statement -/

/-- **Target (Propositions 8.14 and 8.18 on a co-spine, every copied
boundary).** For every co-spine of a full molecule, geometric choices exist
before the dimension, epsilon and the test such that the normalized original
regular source of EVERY measurable nonnegative `Q` equals the co-spine
integral, for every schedule and presentation family. This is the
proposition to be proved; it is not assumed by any declaration. -/
def MixedFixedRootCompositionStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) (full : data.IsFull),
    ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
          ∂selectedAngleMeasure spine d

end

end Boltzmann.Molecule.MixedFixedRootComposition
