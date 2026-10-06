module

public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
public import Boltzmann.Molecule.ActualTopCNativeAngular

/-!
# The canonical C `{3}` kept step with an event indicator

Locked arXiv:2408.07818v3: Proposition 9.1(2), (9.5) and (9.10)--(9.13),
printed pp. 76--77; Proposition 9.3(1), (9.26)--(9.28), printed pp. 78--79;
the per-molecule bound (9.78), printed p. 89.

HUB's published `canonical_kept_gaussian_inventory_step` pays the canonical
C `{3}` head at the clock window `(a, b)` by
`volume (Ioo a b) * collisionLocalizationMass γ d`: the copied test of the
SAME native kernel is written in the original angular chart `θ = (t, ω, v)`
(top-first or bottom-last geometry) and majorized pointwise by
`1_{(a,b)}(t) · exp(−γ|v|²) · C`.  Here the same step carries an extra
support hypothesis `event : ∀ parent, U parent ≠ 0 → parent ∈ E` for a
measurable set `E` of parent states, and the majorant keeps the factor
`1_{E}` read through the SAME chart: the cost becomes the event chart mass

  `canonicalEventMass E γ a b = ∫⁻ θ, 1_{(a,b)}(θ.1) · 1_{chartPreimage E}(θ) · exp(−γ‖θ.2.2‖²) ∂angularMeasure`,

with `canonicalChartPreimage E = {θ | canonicalChartParent θ ∈ E}` and
`canonicalChartParent θ = recoverOriginalCutPair (free, chartChild θ)`.  The
chart children are copies of HUB's private charts (`bottomChartChild`,
`topChartChild`), now public with their coordinate and measurability
lemmas, so that an analytic estimate of the event mass can consume them.
HUB's majorants and the steps before them are private; they are copied
below under new names, with proofs identical except for the indicator.

`canonicalEventMass_le_window` recovers HUB's cost by dropping the event.
The fold wrapper `normal_c_kept_gaussian_inventory_event_step` takes the
event support of the actual current; `..._event_step_uniform` turns a
state-uniform bound `canonicalEventMass ≤ K` into HUB's per-node format.

Nonclaims: no estimate of the event mass (the tube estimate), no choice of
`E`, no whole-word fold or rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEvent

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutFreeFixedParameters MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates
open MixedFixedRootComposition ActualNormalCNativeState ActualTopCCopiedAnchor
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualNormalThreeAngularChart GeneralCutOutputKernelComposition
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback Section92ActualCanonicalPrefixJoint
open Section92ActualCoveredWeightedCanonicalThreeEvent ActualProfileCutTree.P818
open scoped ENNReal InnerProductSpace

noncomputable section

-- copy of the private `current_flux_le_speed` in Section92ActualCanonicalCThreeNativeEvent
private theorem current_flux_le_speedEv {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon) (atom : M.Atom) :
    let pair := (presentations atom).incomingPhasePair raw.1
    definition73IncomingFlux epsilon (raw.2 atom, pair) ≤
      ENNReal.ofReal (1 + ‖pair.1.2 - pair.2.2‖) := by
  intro phases
  let pair : ℝ × (PhasePoint d × PhasePoint d) := (raw.2 atom, phases)
  have radius : ‖pair.2.1.1 - pair.2.2.1 +
      pair.1 • (pair.2.1.2 - pair.2.2.2)‖ = epsilon := (regular atom).2.1
  have unit := norm_definition73ContactNormal positive pair radius
  have innerBound : |⟪pair.2.1.2 - pair.2.2.2,
      definition73ContactNormal epsilon pair⟫_ℝ| ≤ ‖pair.2.1.2 - pair.2.2.2‖ := by
    simpa only [unit, mul_one] using abs_real_inner_le_norm
      (pair.2.1.2 - pair.2.2.2) (definition73ContactNormal epsilon pair)
  have negativeBound : -min (⟪pair.2.1.2 - pair.2.2.2,
      definition73ContactNormal epsilon pair⟫_ℝ) 0 ≤ ‖pair.2.1.2 - pair.2.2.2‖ := by
    rw [← max_neg_neg, neg_zero]
    exact max_le ((neg_le_abs _).trans innerBound) (norm_nonneg _)
  exact ENNReal.ofReal_le_ofReal
    (negativeBound.trans (le_add_of_nonneg_left zero_le_one))
variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

-- copy of the private `copied_child_flux_recovered_parent` in Section92ActualCanonicalCThreeNativeEvent
private theorem copied_child_flux_recovered_parentEv {d : ℕ}
    (full : data.IsFull) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge)
    (regular : ∀ atom, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).incidence.Atom)
    (presentation : (Fixed).incidence.Definition73AtomBranchPresentation atom) :
    definition73IncomingFlux epsilon (child.2 atom, presentation.incomingPhasePair child.1) =
      definition73IncomingFlux epsilon
        ((recoverOriginalCutPair data wf S d (free, child)).2 site,
          (canonicalFamily wf site).incomingPhasePair
            (recoverOriginalCutPair data wf S d (free, child)).1) := by
  let parent := recoverOriginalCutPair data wf S d (free, child)
  let whole := RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginalState
    wf.linePathWellFormed wf.parentAcyclic S parent
  let presentations :=
    RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic S (canonicalFamily wf)
  let restriction := generalCutOutputRealization data wf S false
  have reader := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
  have flux := restriction.definition73IncomingFlux_pullback presentation
    (presentations (restriction.atomEquiv.symm atom).val) whole epsilon
  change definition73IncomingFlux epsilon
    ((ThirtyThreeB.leafReader data wf S d parent).2 atom,
      presentation.incomingPhasePair (ThirtyThreeB.leafReader data wf S d parent).1) = _ at flux
  rw [reader] at flux
  have diagonal := RawIncidence.OvSegment.GeneralCutRegularContactSupport.originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
    (canonicalFamily wf) epsilon parent regular
  have original := RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginal_incomingFlux
    wf.linePathWellFormed wf.parentAcyclic S (canonicalFamily wf) epsilon parent diagonal
      (generalCutOutputAtomEquiv data wf S false atom).val
  have siteRead := ActualNormalCFixedReadback.fixedAtom_original data wf site atom
  exact flux.trans (original.trans (by rw [siteRead]))

-- copy of the private `copiedChildSet` in Section92ActualCanonicalCThreeNativeEvent
private def copiedChildSetEv {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    Set (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :=
  {child | definition73RestrictFixedPhase d (Fixed).incidence child.1 =
    copiedParameters data wf site full free}

-- copy of the private `measurableSet_copiedChildSet` in Section92ActualCanonicalCThreeNativeEvent
private theorem measurableSet_copiedChildSetEv {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    MeasurableSet (copiedChildSetEv data wf site full free) :=
  measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d
    (Fixed).incidence).comp measurable_fst) measurable_const

-- copy of the private `recovered_fixed_of_copied` in Section92ActualCanonicalCThreeNativeEvent
private theorem recovered_fixed_of_copiedEv {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : child ∈ copiedChildSetEv data wf site full free) :
    ActualNormalCFixedReadback.actualFixedReader data wf site
      (recoverOriginalCutPair data wf S d (free, child)) = child := by
  have phases : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge := by
    intro edge
    exact congrFun copied edge
  have read := ThirtyThreeB.leafReader_recover data wf S full (free, child) phases
  simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using read

-- copy of the private `copied_test_flux_recovered_parent` in Section92ActualCanonicalCThreeNativeEvent
private theorem copied_test_flux_recovered_parentEv {d : ℕ}
    (full : data.IsFull) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).incidence.Atom)
    (presentation : (Fixed).incidence.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :
    let parent := recoverOriginalCutPair data wf S d (free, child)
    let test := (copiedChildSetEv data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    definition73IncomingFlux epsilon (child.2 atom, presentation.incomingPhasePair child.1) *
      test child =
      definition73IncomingFlux epsilon
        (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child := by
  intro parent test
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSetEv data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have originalNonzero : U parent ≠ 0 := by
      intro zeroOriginal
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroOriginal)
    have copiedPhases : ∀ edge : Definition73FixedEdge (Fixed).incidence,
        child.1 edge.val = copiedBoundary data wf S full d free edge := by
      intro edge
      exact congrFun copied edge
    have flux := copied_child_flux_recovered_parentEv data wf site full epsilon free child
      copiedPhases (support parent originalNonzero) atom presentation
    exact congrArg (fun phi : ℝ≥0∞ => phi * test child) flux
  · rw [not_ne_iff.mp nonzero, mul_zero, mul_zero]

-- copy of the private `bottomAngularFirst` in Section92ActualCanonicalCThreeNativeEvent
def bottomChartFirst
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount) :
    FixedBottomEdge (Fixed).incidence :=
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  ⟨⟨p.bottomEdgeAtSlot 0,
      (bottomShape data wf site full kind shape (canonicalFamily wf) atom _).mpr (Or.inl rfl)⟩,
    (fixedShape data wf site full kind shape schedule last (canonicalFamily wf) atom _).mpr rfl⟩

-- copy of the private `bottomAngularChild` in Section92ActualCanonicalCThreeNativeEvent
def bottomChartChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence :=
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  let fixed := copiedBottom data wf site full free
  let anchor := fixed (bottomChartFirst data wf site full kind shape schedule last)
  let partner : PhasePoint d :=
    (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  let seed := definition73BottomSeed ((bottomSplit d (Fixed).incidence).symm
    (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  p.updateAllEdgePhaseTimeState seed
    (definition73SerialOutput ((Fixed).incidence.atomKind atom) epsilon
      (theta.1, (anchor, partner)), theta.1)

-- copy of the private `bottomAngularChild_coordinates` in Section92ActualCanonicalCThreeNativeEvent
theorem bottomChartChild_coordinates {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedBottom data wf site full free
      (bottomChartFirst data wf site full kind shape schedule last)
    let partner : PhasePoint d :=
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2)
    let child := bottomChartChild data wf site full kind shape schedule last epsilon free theta
    p.incomingPhasePair child.1 = (anchor, partner) ∧ child.2 atom = theta.1 := by
  intro one atom p anchor partner child
  let fixed := copiedBottom data wf site full free
  let seed := definition73BottomSeed ((bottomSplit d (Fixed).incidence).symm
    (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  let firstEdge := bottomChartFirst data wf site full kind shape schedule last
  have secondNotFixed : p.bottomEdgeAtSlot 1 ∉ (Fixed).incidence.fixedEndEdges := by
    intro member
    have same := (fixedShape data wf site full kind shape schedule last (canonicalFamily wf)
      atom _).mp member
    have slots : (1 : Fin 2) = 0 := p.bottomEdgeAtSlot_injective
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed same
    norm_num at slots
  let secondEdge : ComplementBottomEdge (Fixed).incidence :=
    ⟨⟨p.bottomEdgeAtSlot 1,
      (bottomShape data wf site full kind shape (canonicalFamily wf) atom _).mpr (Or.inr rfl)⟩,
      secondNotFixed⟩
  have firstSeed : seed.1 (p.bottomEdgeAtSlot 0) = anchor := by
    change (definition73BottomSeed _).1 firstEdge.1.val = fixed firstEdge
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun tuple : FixedBottomPhase d (Fixed).incidence ×
        ComplementBottomPhase d (Fixed).incidence => tuple.1 firstEdge)
      ((bottomSplit d (Fixed).incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  have secondSeed : seed.1 (p.bottomEdgeAtSlot 1) = partner := by
    change (definition73BottomSeed _).1 secondEdge.1.val = partner
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun tuple : FixedBottomPhase d (Fixed).incidence ×
        ComplementBottomPhase d (Fixed).incidence => tuple.2 secondEdge)
      ((bottomSplit d (Fixed).incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  have firstRead : child.1 (p.bottomEdgeAtSlot 0) = anchor := by
    change p.updateOutgoingAllEdgePhase _ _ (p.bottomEdgeAtSlot 0) = _
    rw [p.updateOutgoingAllEdgePhase_apply_bottomEnd
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed _ _
        (p.bottomEdgeAtSlot 0) firstEdge.1.property]
    exact firstSeed
  have secondRead : child.1 (p.bottomEdgeAtSlot 1) = partner := by
    change p.updateOutgoingAllEdgePhase _ _ (p.bottomEdgeAtSlot 1) = _
    rw [p.updateOutgoingAllEdgePhase_apply_bottomEnd
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed _ _
        (p.bottomEdgeAtSlot 1) secondEdge.1.property]
    exact secondSeed
  constructor
  · exact Prod.ext firstRead secondRead
  · exact p.updateAllEdgePhaseTimeState_time_self seed _

-- copy of the private `bottomAngularFlux_child` in Section92ActualCanonicalCThreeNativeEvent
private theorem bottomChartFlux_childEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedBottom data wf site full free
      (bottomChartFirst data wf site full kind shape schedule last)
    let child := bottomChartChild data wf site full kind shape schedule last epsilon free theta
    definition73IncomingFlux epsilon (child.2 atom, p.incomingPhasePair child.1) =
      ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) := by
  intro one atom p anchor child
  have coordinates := bottomChartChild_coordinates data wf site full kind shape
    schedule last epsilon free theta
  rw [coordinates.2, coordinates.1]
  exact ActualCStepOriginalFlux.bottom_incomingFlux positive anchor theta

-- copy of the private `topAngularFirst` in Section92ActualCanonicalCThreeNativeEvent
def topChartFirst
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    FixedTopEdge (Fixed).incidence :=
  let index : Fin (Fixed).incidence.atomCount :=
    ⟨0, by rw [fixed_one data wf site shape]; decide⟩
  ActualTopCNativeGeometry.firstFixedTop data wf site full kind shape schedule first
    (canonicalFamily wf) ((ActualTopCFixedState.nativeSchedule data wf site).atomAt index)

-- copy of the private `topAngularChild` in Section92ActualCanonicalCThreeNativeEvent
def topChartChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence :=
  let anchor := copiedTop data wf site full free
    (topChartFirst data wf site full kind shape schedule first)
  let partner := ActualTopCAngularVariables.partner epsilon anchor theta
  ActualTopCFixedState.nativeDecode data wf site full kind shape schedule first
    (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site) free partner
    (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, partner)))

-- copy of the private `topAngularFlux_child` in Section92ActualCanonicalCThreeNativeEvent
private theorem topChartFlux_childEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let index : Fin (Fixed).incidence.atomCount :=
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedTop data wf site full free
      (topChartFirst data wf site full kind shape schedule first)
    let child := topChartChild data wf site full kind shape schedule first epsilon free theta
    definition73IncomingFlux epsilon (child.2 atom, p.incomingPhasePair child.1) =
      ActualTopCAngularVariables.flux anchor theta := by
  intro index atom p anchor child
  have coordinates := ActualTopCFixedState.nativeDecode_coordinates data wf site full kind
    shape schedule first (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site)
      free (ActualTopCAngularVariables.partner epsilon anchor theta)
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)))
  have clock : child.2 atom = theta.1 := coordinates.2.2
  have incoming : p.incomingPhasePair child.1 =
      definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)) := coordinates.1
  rw [clock, incoming]
  exact ActualCStepOriginalFlux.top_incomingFlux positive anchor theta

-- copy of the private `bottom_copied_test_original_flux_integral` in Section92ActualCanonicalCThreeNativeEvent
private theorem bottom_copied_test_original_flux_integralEv {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (measurableTest : Measurable ((copiedChildSetEv data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))))) :
    let test := (copiedChildSetEv data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ child, test child ∂retainedFixedBottomKernel
        (ActualNormalCNativeSource.nativeSchedule data wf site)
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom data wf site full free)) =
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        let child := bottomChartChild data wf site full kind shape schedule last epsilon
          free (time, (omega, velocity))
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂volume ∂collisionSphereMeasure d := by
  intro test
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have angular := ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    dimension (ActualNormalCNativeSource.nativeSchedule data wf site)
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
    (bottomShape data wf site full kind shape (canonicalFamily wf) atom)
    (fixedShape data wf site full kind shape schedule last (canonicalFamily wf) atom)
    positive (copiedBottom data wf site full free) measurableTest
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min (⟪(copiedBottom data wf site full free
          (bottomChartFirst data wf site full kind shape schedule last)).2 - velocity,
          (omega : Velocity d)⟫_ℝ) 0) * test
            (bottomChartChild data wf site full kind shape schedule last epsilon free
              (time, (omega, velocity))) ∂volume ∂collisionSphereMeasure d := angular
    _ = _ := by
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro velocity
      let child := bottomChartChild data wf site full kind shape schedule last epsilon free
        (time, (omega, velocity))
      have flux := bottomChartFlux_childEv data wf site full kind shape schedule last epsilon
        positive free (time, (omega, velocity))
      rw [← flux]
      exact copied_test_flux_recovered_parentEv data wf site full epsilon free U support atom
        presentation child

-- copy of the private `top_copied_test_original_flux_integral` in Section92ActualCanonicalCThreeNativeEvent
private theorem top_copied_test_original_flux_integralEv {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (measurableTest : Measurable ((copiedChildSetEv data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))))) :
    let test := (copiedChildSetEv data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ child, test child ∂retainedFixedTopKernel
        (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop data wf site full free)) =
      ∫⁻ theta,
        let child := topChartChild data wf site full kind shape schedule first epsilon free theta
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂ActualNormalThreeAngularChart.angularMeasure d := by
  intro test
  let one := fixed_one data wf site shape
  let index : Fin (Fixed).incidence.atomCount := ⟨0, by rw [one]; decide⟩
  let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
  let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have angular := ActualTopCAngularVariables.lintegral_retainedFixedTopKernel_C_original_angular
    dimension (ActualTopCFixedState.nativeSchedule data wf site)
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
    (ActualTopCNativeGeometry.topShape data wf site full kind shape (canonicalFamily wf) atom)
    (ActualTopCNativeGeometry.fixedShape data wf site full kind shape schedule first
      (canonicalFamily wf) atom) (fixed_kind data wf site kind atom)
    positive (copiedTop data wf site full free) measurableTest
  calc
    _ = ∫⁻ theta, ActualTopCAngularVariables.flux
        (copiedTop data wf site full free
          (topChartFirst data wf site full kind shape schedule first)) theta *
        test (topChartChild data wf site full kind shape schedule first epsilon free theta)
        ∂ActualNormalThreeAngularChart.angularMeasure d := angular
    _ = _ := by
      apply lintegral_congr
      intro theta
      let child := topChartChild data wf site full kind shape schedule first epsilon free theta
      have flux := topChartFlux_childEv data wf site full kind shape schedule first epsilon
        positive free theta
      rw [← flux]
      exact copied_test_flux_recovered_parentEv data wf site full epsilon free U support atom
        presentation child

-- copy of the private `canonicalCopiedAngularSource` in Section92ActualCanonicalCThreeNativeEvent
private def canonicalCopiedAngularSourceEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let test := (copiedChildSetEv data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  match geometry with
  | Sum.inl first =>
      ∫⁻ theta,
        let child := topChartChild data wf site full kind shape first.1 first.2 epsilon free theta
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂ActualNormalThreeAngularChart.angularMeasure d
  | Sum.inr last =>
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        let child := bottomChartChild data wf site full kind shape last.1 last.2 epsilon free
          (time, (omega, velocity))
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂volume ∂collisionSphereMeasure d

-- copy of the private `canonicalCopiedAngularMass` in Section92ActualCanonicalCThreeNativeEvent
private def canonicalCopiedAngularMassEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let test := (copiedChildSetEv data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  match geometry with
  | Sum.inl first =>
      ∫⁻ theta, test (topChartChild data wf site full kind shape first.1 first.2 epsilon free theta)
        ∂ActualNormalThreeAngularChart.angularMeasure d
  | Sum.inr last =>
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        test (bottomChartChild data wf site full kind shape last.1 last.2 epsilon free
          (time, (omega, velocity))) ∂volume ∂collisionSphereMeasure d

-- copy of the private `canonical_copied_angular_le_mass` in Section92ActualCanonicalCThreeNativeEvent
private theorem canonical_copied_angular_le_massEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U V : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (paid : ∀ current, definition73IncomingFlux epsilon
      (current.2 site, (canonicalFamily wf site).incomingPhasePair current.1) * U current ≤ V current) :
    canonicalCopiedAngularSourceEv data wf site full kind shape geometry epsilon free U ≤
      canonicalCopiedAngularMassEv data wf site full kind shape geometry epsilon free V := by
  let parent := fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
    recoverOriginalCutPair data wf S d (free, child)
  let copied := copiedChildSetEv data wf site full free
  have bound : ∀ child,
      definition73IncomingFlux epsilon
        ((parent child).2 site, (canonicalFamily wf site).incomingPhasePair (parent child).1) *
          copied.indicator (U ∘ parent) child ≤ copied.indicator (V ∘ parent) child := by
    intro child
    by_cases member : child ∈ copied
    · simpa only [Set.indicator_of_mem member, Function.comp_apply] using paid (parent child)
    · simp only [Set.indicator_of_notMem member, mul_zero, le_refl]
  cases geometry with
  | inl first =>
      dsimp only [canonicalCopiedAngularSourceEv, canonicalCopiedAngularMassEv]
      apply lintegral_mono
      intro theta
      simpa only [parent, copied, Function.comp_def] using
        bound (topChartChild data wf site full kind shape first.1 first.2 epsilon free theta)
  | inr last =>
      dsimp only [canonicalCopiedAngularSourceEv, canonicalCopiedAngularMassEv]
      apply lintegral_mono
      intro time
      apply lintegral_mono
      intro omega
      apply lintegral_mono
      intro velocity
      simpa only [parent, copied, Function.comp_def] using
        bound (bottomChartChild data wf site full kind shape
          last.1 last.2 epsilon free (time, (omega, velocity)))

-- copy of the private `canonical_c_parent_gaussian_split` in Section92ActualCanonicalCThreeNativeEvent
private theorem canonical_c_parent_gaussian_splitEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma : ℝ) (atom : (Fixed).incidence.Atom)
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ a, parent ∈
      (canonicalFamily wf a).definition73RegularContactStateSet epsilon) :
    let freeState := ActualNativeKeptFreeReadback.freeReader data wf S d parent
    let child := generalCutOutputState data wf S false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S parent)
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2) =
      Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
        ‖(freeState.1 edge).2‖ ^ 2) *
      Real.exp (-gamma * ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  intro freeState child p
  let fixed := definition73RestrictFixedPhase d data.incidence parent.1
  let star := (definition73RestrictStarPhase d data.incidence parent.1, parent.2)
  let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf S d star
  let chartChild :=
    (definition73GlueFixedPhase d (Fixed).incidence
      (generalCutOutputFixedParameters data wf S d false
        (generalCutAnchoredParameters data wf S d fixed chart.1)) chart.2.1, chart.2.2)
  have glue : definition73GlueFixedPhase d data.incidence fixed star.1 = parent.1 := by
    have same := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).apply_symm_apply
      parent.1
    rw [NonfullFixedCoordinateTransfer.starFixedPhaseMeasurableEquiv_symm_apply] at same
    exact same
  have fixedReader := generalCutAnchoredOutputState_eq_phaseReader data wf S d fixed star false
  rw [glue] at fixedReader
  have chartChildRead : chartChild = child := by
    have reader := fixedReader.symm
    dsimp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput] at reader
    rw [generalCutWholeOutputMeasurableEquiv_original] at reader
    exact reader
  have regularChild : ∀ atom, child ∈
      (nativePresentations data wf site full kind shape (canonicalFamily wf) atom).definition73RegularContactStateSet epsilon := by
    intro atom
    have inherited := (HardSphere.q1217_actual_cut_contact_iff data wf S
      (canonicalFamily wf) d epsilon fixed star).mp (by simpa only [glue] using regular)
    let family := generalCutOutputBranchPresentationFamily data wf S false
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic S
        (canonicalFamily wf))
    have contact : chartChild ∈ (family atom).definition73RegularContactStateSet epsilon := by
      simpa only [chartChild, chart, generalCutOutputParameterizedState,
        generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original]
          using inherited false atom
    rw [chartChildRead] at contact
    rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed (family atom)
      (nativePresentations data wf site full kind shape (canonicalFamily wf) atom) epsilon]
    exact contact
  have signed : ((∑ edge ∈ (Fixed).incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2) -
        ∑ edge ∈ (Fixed).incidence.fixedEndEdges, ‖(child.1 edge).2‖ ^ 2) =
      ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2 := by
    cases geometry with
    | inl first =>
        exact Section92ActualWordCanonicalPartnerBudget.canonical_top_signed_energy
          data wf site full kind shape first.1 first.2 epsilon atom child regularChild
    | inr last =>
        exact Section92ActualWordCanonicalPartnerBudget.canonical_bottom_signed_energy
          data wf site full kind shape last.1 last.2 atom child
  have energy := Section92ActualOriginalPrefixBottomEnergy.actual_cut_signed_end_energy_add
    data wf S d epsilon (canonicalFamily wf) parent regular
  have freeFull : (Free).incidence.fixedEndEdges = ∅ :=
    ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf S full
  have sourceFull : data.incidence.fixedEndEdges = ∅ := full
  dsimp only at energy
  simp only [freeFull, sourceFull, Finset.sum_empty, sub_zero] at energy
  rw [signed] at energy
  rw [← energy, mul_add, Real.exp_add]

/-- The exact Gaussian split uses the SAME copied child and free state
of the recovered canonical parent.  It is an identity before integration. -/
-- copy of the private `copied_c_parent_gaussian_split` in Section92ActualCanonicalCThreeNativeEvent
private theorem copied_c_parent_gaussian_splitEv {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma : ℝ) (atom : (Fixed).incidence.Atom)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : child ∈ copiedChildSetEv data wf site full free)
    (regular : ∀ a, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf a).definition73RegularContactStateSet epsilon) :
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖((recoverOriginalCutPair data wf S d (free, child)).1 edge).2‖ ^ 2) =
      Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2) *
      Real.exp (-gamma * ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  intro presentation
  have split := canonical_c_parent_gaussian_splitEv data wf site full kind shape geometry
    epsilon gamma atom (recoverOriginalCutPair data wf S d (free, child)) regular
  have freeRead := ActualNativeKeptFreeReadback.freeReader_recover_of_full
    data wf S d full (free, child)
  have fixedRead := recovered_fixed_of_copiedEv data wf site full free child copied
  change generalCutOutputState data wf S false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S
        (recoverOriginalCutPair data wf S d (free, child))) = child at fixedRead
  dsimp only at split
  rw [freeRead, fixedRead] at split
  exact split

-- copy of the private `angular_partner_gaussian_window_mass` in Section92ActualCanonicalCThreeNativeEvent
private theorem angular_partner_gaussian_window_massEv {d : ℕ}
    (gamma a b : ℝ) (D : ℝ≥0∞) :
    (∫⁻ theta : ActualNormalThreeAngularChart.AngularVariables d,
      (Set.Ioo a b).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) theta.1
        ∂ActualNormalThreeAngularChart.angularMeasure d) =
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
  let F : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (fun _ =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) theta.1
  have FMeas : Measurable F := by
    have gaussian : Measurable (fun theta :
        ActualNormalThreeAngularChart.AngularVariables d =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) := by fun_prop
    have clockMeasurable : MeasurableSet
        (Prod.fst ⁻¹' Set.Ioo a b : Set (ActualNormalThreeAngularChart.AngularVariables d)) :=
      measurableSet_Ioo.preimage measurable_fst
    have same : F = (Prod.fst ⁻¹' Set.Ioo a b).indicator
        (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
          ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) := by
      funext theta
      dsimp only [F]
      by_cases inside : theta.1 ∈ Set.Ioo a b
      · have preimage : theta ∈ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_mem inside, Set.indicator_of_mem preimage]
      · have preimage : theta ∉ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem preimage]
    rw [same]
    exact gaussian.indicator clockMeasurable
  have angular : (∫⁻ theta, F theta ∂ActualNormalThreeAngularChart.angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
    unfold ActualNormalThreeAngularChart.angularMeasure
    rw [lintegral_prod _ FMeas.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _
      (FMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [angular]
  have velocitySphere : (∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
      ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) * D
        ∂volume ∂collisionSphereMeasure d) = collisionLocalizationMass gamma d * D := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_partnerSphere_gaussian_mul gamma D
  have inner : ∀ time : ℝ,
      (∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d) =
      (Set.Ioo a b).indicator (fun _ => collisionLocalizationMass gamma d * D) time := by
    intro time
    by_cases member : time ∈ Set.Ioo a b
    · simpa only [F, Set.indicator_of_mem member] using velocitySphere
    · simp only [F, Set.indicator_of_notMem member, lintegral_zero]
  calc
    _ = ∫⁻ time : ℝ,
        (Set.Ioo a b).indicator (fun _ => collisionLocalizationMass gamma d * D) time ∂volume :=
      lintegral_congr inner
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Ioo]
      ac_rfl


/-! ## The chart of the majorants and its event mass -/

/-- The bottom-last chart is measurable in the angular variables. -/
theorem measurable_bottomChartChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    Measurable (bottomChartChild data wf site full kind shape schedule last epsilon free) := by
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  let fixed := copiedBottom data wf site full free
  let anchor := fixed (bottomChartFirst data wf site full kind shape schedule last)
  let partner : ActualNormalThreeAngularChart.AngularVariables d → PhasePoint d := fun theta =>
    (anchor.1 + theta.1 • (anchor.2 - theta.2.2) - epsilon • (theta.2.1 : Velocity d), theta.2.2)
  have hnormal : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      (theta.2.1 : Velocity d)) := measurable_subtype_coe.comp measurable_snd.fst
  have hvelocity : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      theta.2.2) := measurable_snd.snd
  have hpartner : Measurable partner :=
    ((measurable_const.add (measurable_fst.smul (measurable_const.sub hvelocity))).sub
      (hnormal.const_smul epsilon)).prodMk hvelocity
  have hseed : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      definition73BottomSeed ((bottomSplit d (Fixed).incidence).symm
        (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner theta))) :=
    measurable_definition73BottomSeed.comp ((bottomSplit d (Fixed).incidence).symm.measurable.comp
      (measurable_const.prodMk (measurable_pi_lambda _ fun _ => hpartner)))
  have houtput : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      (definition73SerialOutput ((Fixed).incidence.atomKind atom) epsilon
        (theta.1, (anchor, partner theta)), theta.1)) :=
    ((continuous_definition73SerialOutput _ epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk hpartner))).prodMk measurable_fst
  exact p.measurable_updateAllEdgePhaseTimeState.comp (hseed.prodMk houtput)

/-- The top-first chart is measurable in the angular variables: it is the
literal native retained-top state of `ActualTopCFixedState`. -/
theorem measurable_topChartChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    Measurable (topChartChild data wf site full kind shape schedule first epsilon free) := by
  let scheduleB := ActualTopCFixedState.nativeSchedule data wf site
  let index : Fin (Fixed).incidence.atomCount :=
    ⟨0, by rw [fixed_one data wf site shape]; decide⟩
  let P := nativePresentations data wf site full kind shape (canonicalFamily wf)
  let owners := BackwardPrefixSuccessor.actualBottomOwnerPair scheduleB P index
  let anchor := copiedTop data wf site full free
    (topChartFirst data wf site full kind shape schedule first)
  let partner : ActualNormalThreeAngularChart.AngularVariables d → PhasePoint d := fun theta =>
    ActualTopCAngularVariables.partner epsilon anchor theta
  let output := fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
    definition73SerialOutput .C epsilon (theta.1, (anchor, partner theta))
  have htime : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      theta.1) := measurable_fst
  have hvelocity : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      theta.2.2) := measurable_snd.snd
  have hnormal : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      (theta.2.1 : Velocity d)) := measurable_subtype_coe.comp measurable_snd.fst
  have hpartner : Measurable partner :=
    ((measurable_const.add (htime.smul (measurable_const.sub hvelocity))).add
      (hnormal.const_smul epsilon)).prodMk hvelocity
  have houtput : Measurable output :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp
      (htime.prodMk (measurable_const.prodMk hpartner))
  let top := fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
    (topSplit (generalCutOutputData_wellFormed data wf S false).linePathWellFormed).symm
      (copiedTop data wf site full free, fun _ : ComplementTopLine
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed => partner theta)
  have htop : Measurable top :=
    (topSplit (generalCutOutputData_wellFormed data wf S false).linePathWellFormed).symm.measurable.comp
      (measurable_const.prodMk (measurable_pi_lambda _ fun _ => hpartner))
  have hlines : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      Function.update (Function.update (top theta) owners.1 (output theta).1)
        owners.2 (output theta).2) := by fun_prop
  change Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
    TerminalFixedTopRawSurface.terminalRawChart scheduleB
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed P index
      (fixed_one data wf site shape).symm
      (definition73GrowingHistoryAppend 0
        (BackwardPrefixBase.backwardZeroHistory
          (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
          (Function.update (Function.update (top theta) owners.1 (output theta).1)
            owners.2 (output theta).2),
          ((anchor, partner theta), theta.1))))
  exact (TerminalFixedTopRawSurface.terminalRawChart scheduleB
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed P index
      (fixed_one data wf site shape).symm).measurable.comp
    ((measurable_definition73GrowingHistoryAppend (d := d) 0).comp
      (((BackwardPrefixBase.measurable_backwardZeroHistory (d := d)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed).comp hlines).prodMk
        ((measurable_const.prodMk hpartner).prodMk htime)))

/-- The top-first chart reads its genuine C coordinates: the outgoing pair is
the copied anchor and the PLUS-sign partner, the incoming pair is the C
update, and the clock is `θ.1`. -/
theorem topChartChild_coordinates {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let index : Fin (Fixed).incidence.atomCount :=
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedTop data wf site full free
      (topChartFirst data wf site full kind shape schedule first)
    let partner := ActualTopCAngularVariables.partner epsilon anchor theta
    let child := topChartChild data wf site full kind shape schedule first epsilon free theta
    p.incomingPhasePair child.1 = definition73SerialOutput .C epsilon (theta.1, (anchor, partner)) ∧
      p.outgoingPhasePair child.1 = (anchor, partner) ∧ child.2 atom = theta.1 := by
  intro index atom p anchor partner child
  exact ActualTopCFixedState.nativeDecode_coordinates data wf site full kind
    shape schedule first (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site)
      free partner (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, partner)))

/-- **The chart parent.**  The parent state, through the SAME angular chart
as the majorants, of a chart point `θ = (t, ω, v)`. -/
def canonicalChartParent {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  match geometry with
  | Sum.inl first => recoverOriginalCutPair data wf S d
      (free, topChartChild data wf site full kind shape first.1 first.2 epsilon free theta)
  | Sum.inr last => recoverOriginalCutPair data wf S d
      (free, bottomChartChild data wf site full kind shape last.1 last.2 epsilon free theta)

theorem measurable_canonicalChartParent {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    Measurable (canonicalChartParent data wf site full kind shape geometry epsilon free) := by
  cases geometry with
  | inl first =>
      exact (measurable_recoverOriginalCutPair data wf S d).comp (measurable_const.prodMk
        (measurable_topChartChild data wf site full kind shape first.1 first.2 epsilon free))
  | inr last =>
      exact (measurable_recoverOriginalCutPair data wf S d).comp (measurable_const.prodMk
        (measurable_bottomChartChild data wf site full kind shape last.1 last.2 epsilon free))

/-- **The chart preimage** of a set `E` of parent states: the chart points
whose parent, through the same chart, lies in `E`. -/
def canonicalChartPreimage {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    Set (ActualNormalThreeAngularChart.AngularVariables d) :=
  canonicalChartParent data wf site full kind shape geometry epsilon free ⁻¹' E

theorem measurableSet_canonicalChartPreimage {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (measurableE : MeasurableSet E) :
    MeasurableSet (canonicalChartPreimage data wf site full kind shape geometry epsilon free E) :=
  measurable_canonicalChartParent data wf site full kind shape geometry epsilon free measurableE

/-- **The event chart integral** of a set `P` of chart points: the clock
window, the event and the partner Gaussian over the SAME angular chart
measure as HUB's window mass. -/
def chartEventIntegral {d : ℕ} (P : Set (ActualNormalThreeAngularChart.AngularVariables d))
    (gamma a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ theta, (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      P.indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))
    ∂ActualNormalThreeAngularChart.angularMeasure d

theorem measurable_chartEventIntegrand {d : ℕ}
    (P : Set (ActualNormalThreeAngularChart.AngularVariables d)) (measurableP : MeasurableSet P)
    (gamma a b : ℝ) :
    Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        P.indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))) := by
  have window : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1) :=
    (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
  have event : Measurable
      (P.indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞)) :=
    measurable_const.indicator measurableP
  have gaussian : Measurable (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))) := by fun_prop
  exact (window.mul event).mul gaussian

/-- Dropping the event recovers HUB's window cost. -/
theorem chartEventIntegral_le_window {d : ℕ}
    (P : Set (ActualNormalThreeAngularChart.AngularVariables d)) (gamma a b : ℝ) :
    chartEventIntegral P gamma a b ≤ volume (Set.Ioo a b) * collisionLocalizationMass gamma d := by
  have pointwise (theta : ActualNormalThreeAngularChart.AngularVariables d) :
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        P.indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤
      (Set.Ioo a b).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * 1) theta.1 := by
    by_cases window : theta.1 ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem window, Set.indicator_of_mem window, Pi.one_apply, one_mul,
        mul_one, mul_comm]
      apply mul_le_of_le_one_right (_root_.zero_le)
      exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · rw [Set.indicator_of_notMem window, Set.indicator_of_notMem window, zero_mul, zero_mul]
  calc
    _ ≤ ∫⁻ theta, (Set.Ioo a b).indicator (fun _ =>
          ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * 1) theta.1
          ∂ActualNormalThreeAngularChart.angularMeasure d := lintegral_mono pointwise
    _ = volume (Set.Ioo a b) * collisionLocalizationMass gamma d * 1 :=
      angular_partner_gaussian_window_massEv (d := d) gamma a b 1
    _ = _ := mul_one _

/-- **The event chart mass** replacing `volume (Ioo a b) * collisionLocalizationMass γ d`. -/
def canonicalEventMass {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (gamma a b : ℝ) : ℝ≥0∞ :=
  chartEventIntegral
    (canonicalChartPreimage data wf site full kind shape geometry epsilon free E) gamma a b

/-- Dropping the event recovers HUB's window cost. -/
theorem canonicalEventMass_le_window {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (gamma a b : ℝ) :
    canonicalEventMass data wf site full kind shape geometry epsilon free E gamma a b ≤
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d :=
  chartEventIntegral_le_window _ gamma a b

/-! ## The majorants with the event indicator -/

-- HUB's `bottom_copied_gaussian_majorant`, with the event factor kept.
private theorem bottom_copied_gaussian_event_majorant {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (event : ∀ parent, U parent ≠ 0 → parent ∈ E)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let child := bottomChartChild data wf site full kind shape schedule last epsilon free theta
    (copiedChildSetEv data wf site full free).indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ≤
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        (canonicalChartPreimage data wf site full kind shape (Sum.inr ⟨schedule, last⟩) epsilon
          free E).indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) *
          (D free * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
  intro child
  let test := (copiedChildSetEv data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSetEv data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have nonzeroParent : U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 := by
      intro zeroParent
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroParent)
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    have coordinates := bottomChartChild_coordinates data wf site full kind shape
      schedule last epsilon free theta
    change presentation.incomingPhasePair child.1 = _ ∧ child.2 atom = theta.1 at coordinates
    have partnerVelocity : (child.1 (presentation.bottomEdgeAtSlot 1)).2 = theta.2.2 := by
      simpa only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
        RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot,
        RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_one] using
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) coordinates.1
    have time : theta.1 ∈ Set.Ioo a b :=
      coordinates.2 ▸ clocks child nonzeroParent atom
    have inEvent : theta ∈ canonicalChartPreimage data wf site full kind shape
        (Sum.inr ⟨schedule, last⟩) epsilon free E := event _ nonzeroParent
    have split := copied_c_parent_gaussian_splitEv data wf site full kind shape
      (Sum.inr ⟨schedule, last⟩) epsilon gamma atom free child copied
        (support _ nonzeroParent)
    dsimp only at split
    rw [partnerVelocity] at split
    have bound := previous (recoverOriginalCutPair data wf S d (free, child))
    rw [ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full,
      split, ENNReal.ofReal_mul (Real.exp_nonneg _)] at bound
    rw [Set.indicator_of_mem copied, Set.indicator_of_mem time, Set.indicator_of_mem inEvent,
      Pi.one_apply, Pi.one_apply, one_mul, one_mul]
    exact bound.trans_eq (by ac_rfl)
  · change test child ≤ _
    rw [not_ne_iff.mp nonzero]
    exact bot_le

-- HUB's `top_copied_gaussian_majorant`, with the event factor kept.
private theorem top_copied_gaussian_event_majorant {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (event : ∀ parent, U parent ≠ 0 → parent ∈ E)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let child := topChartChild data wf site full kind shape schedule first epsilon free theta
    (copiedChildSetEv data wf site full free).indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ≤
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        (canonicalChartPreimage data wf site full kind shape (Sum.inl ⟨schedule, first⟩) epsilon
          free E).indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) *
          (D free * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
  intro child
  let test := (copiedChildSetEv data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSetEv data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have nonzeroParent : U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 := by
      intro zeroParent
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroParent)
    let index : Fin (Fixed).incidence.atomCount :=
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedTop data wf site full free
      (topChartFirst data wf site full kind shape schedule first)
    have coordinates := ActualTopCFixedState.nativeDecode_coordinates data wf site full kind
      shape schedule first (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site)
        free (ActualTopCAngularVariables.partner epsilon anchor theta)
        (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor,
          ActualTopCAngularVariables.partner epsilon anchor theta)))
    change presentation.incomingPhasePair child.1 = _ ∧
      presentation.outgoingPhasePair child.1 = _ ∧ child.2 atom = theta.1 at coordinates
    have partnerVelocity : (child.1 (presentation.topEdgeAtSlot 1)).2 = theta.2.2 := by
      simpa only [RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
        RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot,
        RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_one,
        ActualTopCAngularVariables.partner] using
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) coordinates.2.1
    have time : theta.1 ∈ Set.Ioo a b :=
      coordinates.2.2 ▸ clocks child nonzeroParent atom
    have inEvent : theta ∈ canonicalChartPreimage data wf site full kind shape
        (Sum.inl ⟨schedule, first⟩) epsilon free E := event _ nonzeroParent
    have split := copied_c_parent_gaussian_splitEv data wf site full kind shape
      (Sum.inl ⟨schedule, first⟩) epsilon gamma atom free child copied
        (support _ nonzeroParent)
    dsimp only at split
    rw [partnerVelocity] at split
    have bound := previous (recoverOriginalCutPair data wf S d (free, child))
    rw [ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full,
      split, ENNReal.ofReal_mul (Real.exp_nonneg _)] at bound
    rw [Set.indicator_of_mem copied, Set.indicator_of_mem time, Set.indicator_of_mem inEvent,
      Pi.one_apply, Pi.one_apply, one_mul, one_mul]
    exact bound.trans_eq (by ac_rfl)
  · change test child ≤ _
    rw [not_ne_iff.mp nonzero]
    exact bot_le

-- HUB's `canonical_copied_angular_gaussian_bound`, with the event factor kept.
private theorem canonical_copied_angular_gaussian_event_bound {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ parent, U parent ≠ 0 → parent ∈ E) :
    canonicalCopiedAngularMassEv data wf site full kind shape geometry epsilon free U ≤
      canonicalEventMass data wf site full kind shape geometry epsilon free E gamma a b *
        (D free * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
  let C := D free * ENNReal.ofReal (Real.exp (-gamma *
    ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))
  let P := canonicalChartPreimage data wf site full kind shape geometry epsilon free E
  let F : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      P.indicator (1 : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞) theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * C
  have FMeas : Measurable F :=
    (measurable_chartEventIntegrand P (measurableSet_canonicalChartPreimage data wf site full kind
      shape geometry epsilon free E measurableE) gamma a b).mul measurable_const
  have mass : (∫⁻ theta, F theta ∂ActualNormalThreeAngularChart.angularMeasure d) =
      canonicalEventMass data wf site full kind shape geometry epsilon free E gamma a b * C :=
    lintegral_mul_const C (measurable_chartEventIntegrand P
      (measurableSet_canonicalChartPreimage data wf site full kind shape geometry epsilon free E
        measurableE) gamma a b)
  cases geometry with
  | inl first =>
      dsimp only [canonicalCopiedAngularMassEv]
      exact (lintegral_mono (fun theta =>
        top_copied_gaussian_event_majorant data wf site full kind shape first.1 first.2
          epsilon gamma a b free U D support previous clocks E event theta)).trans_eq mass
  | inr last =>
      have iterated : (∫⁻ theta, F theta ∂ActualNormalThreeAngularChart.angularMeasure d) =
          ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
            F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
        unfold ActualNormalThreeAngularChart.angularMeasure
        rw [lintegral_prod _ FMeas.aemeasurable]
        apply lintegral_congr
        intro time
        exact lintegral_prod _
          (FMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      dsimp only [canonicalCopiedAngularMassEv]
      calc
        _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
            F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
          apply lintegral_mono
          intro time
          apply lintegral_mono
          intro omega
          apply lintegral_mono
          intro velocity
          exact bottom_copied_gaussian_event_majorant data wf site full kind shape last.1 last.2
            epsilon gamma a b free U D support previous clocks E event (time, (omega, velocity))
        _ = _ := iterated.symm.trans mass

/-! ## The canonical C `{3}` step with an event indicator -/

/-- **(B) The canonical C `{3}` kept step with an event indicator.**  HUB's
`canonical_kept_gaussian_inventory_step` with the extra support hypothesis
`event`: the window cost `volume (Ioo a b) * collisionLocalizationMass γ d`
is replaced by the event chart mass of the SAME chart. -/
theorem canonical_kept_gaussian_inventory_event_step {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (freeTree : ActualProfileCutTree.CutTree (Free)
      (generalCutOutputData_wellFormed data wf S true))
    (next : CoSpine freeTree)
    (epsilon gamma a b : ℝ) (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableU : Measurable U)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next) d parent))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ parent, U parent ≠ 0 → parent ∈ E) :
    let value := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ parent, U parent ∂(KeptStep.normalC (wf := wf) site kind shape geometry).kernel
        full d epsilon free)
    value ≤ canonicalEventMass data wf site full kind shape geometry epsilon free E gamma a b *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2))) ∧ value ≠ ⊤ := by
  intro value
  let speed := fun parent : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    1 + ‖((canonicalFamily wf site).incomingPhasePair parent.1).1.2 -
      ((canonicalFamily wf site).incomingPhasePair parent.1).2.2‖
  let V := fun parent => ENNReal.ofReal (speed parent) * U parent
  let D := fun state : Definition73AllEdgeRealAssociatedVariables d (Free).incidence =>
    C / ENNReal.ofReal (nativeUnpaidSpeed next d state)
  have vNonzero (parent) (nonzero : V parent ≠ 0) : U parent ≠ 0 := by
    intro zeroU
    exact nonzero (by dsimp only [V]; rw [zeroU, mul_zero])
  have vSupport : ∀ parent, V parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon :=
    fun parent nonzero => support parent (vNonzero parent nonzero)
  have vPrevious : ∀ parent, V parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)) := by
    intro parent
    by_cases nonzero : U parent ≠ 0
    · have contacts := support parent nonzero
      have factor := native_unpaid_speed_factor_kept_singleton data wf site
        (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next d epsilon
          parent contacts
      have speedPositive : 0 < speed parent := by
        dsimp only [speed]
        positivity
      have speedNonzero : ENNReal.ofReal (speed parent) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr speedPositive)
      have bound := previous parent
      rw [factor, ENNReal.ofReal_mul speedPositive.le] at bound
      have paid := mul_le_mul' bound (le_refl (ENNReal.ofReal (speed parent)))
      rw [ENNReal.div_mul _ (Or.inr speedNonzero) (Or.inr ENNReal.ofReal_ne_top),
        mul_comm (ENNReal.ofReal (speed parent)),
        ENNReal.mul_div_cancel_right speedNonzero ENNReal.ofReal_ne_top] at paid
      exact (show V parent = U parent * ENNReal.ofReal (speed parent) by
        dsimp only [V]; ac_rfl).trans_le (paid.trans_eq (by
          dsimp only [D]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl))
    · dsimp only [V]
      rw [not_ne_iff.mp nonzero, mul_zero]
      exact bot_le
  have vEvent : ∀ parent, V parent ≠ 0 → parent ∈ E :=
    fun parent nonzero => event parent (vNonzero parent nonzero)
  have paid : ∀ parent, definition73IncomingFlux epsilon
      (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * U parent ≤ V parent := by
    intro parent
    by_cases nonzero : U parent ≠ 0
    · exact mul_le_mul' (current_flux_le_speedEv (canonicalFamily wf) epsilon positive
        parent (support parent nonzero) site) le_rfl
    · dsimp only [V]
      rw [not_ne_iff.mp nonzero, mul_zero, mul_zero]
  have originalMeasurable : Measurable
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))) :=
    measurableU.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      ((measurable_const (a := free)).prodMk measurable_id))
  have testMeasurable := originalMeasurable.indicator
    (measurableSet_copiedChildSetEv data wf site full free)
  have primitive : value = canonicalCopiedAngularSourceEv data wf site full kind shape geometry
      epsilon free U := by
    cases geometry with
    | inl first =>
        dsimp only [value]
        rw [Section92CanonicalNormalCOriginalObservable.canonical_top_lintegral
          data wf site full kind shape first.1 first.2 d epsilon free U measurableU]
        have same : (∫⁻ child, U (recoverOriginalCutPair data wf S d (free, child))
            ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
              (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
              (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
              (copiedTop data wf site full free)) =
            ∫⁻ child, (copiedChildSetEv data wf site full free).indicator
              (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
                ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
                  (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
                  (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
                  (copiedTop data wf site full free) := by
          apply lintegral_congr_ae
          filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_top_native_ae_fixed
            data wf site full kind shape first.1 first.2 d epsilon free] with child copied
          change child ∈ copiedChildSetEv data wf site full free at copied
          exact (Set.indicator_of_mem copied
            (fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
              U (recoverOriginalCutPair data wf S d (free, child)))).symm
        rw [same]
        exact top_copied_test_original_flux_integralEv data wf site dimension full kind shape
          first.1 first.2 epsilon positive free U support testMeasurable
    | inr last =>
        dsimp only [value]
        rw [Section92CanonicalNormalCOriginalObservable.canonical_bottom_lintegral
          data wf site full kind shape last.1 last.2 d epsilon free U measurableU]
        have same : (∫⁻ child, U (recoverOriginalCutPair data wf S d (free, child))
            ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
              (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
              (copiedBottom data wf site full free)) =
            ∫⁻ child, (copiedChildSetEv data wf site full free).indicator
              (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
                ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
                  (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
                  (copiedBottom data wf site full free) := by
          apply lintegral_congr_ae
          filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_bottom_native_ae_fixed
            data wf site full kind shape last.1 last.2 d epsilon free] with child copied
          change child ∈ copiedChildSetEv data wf site full free at copied
          exact (Set.indicator_of_mem copied
            (fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
              U (recoverOriginalCutPair data wf S d (free, child)))).symm
        rw [same]
        exact bottom_copied_test_original_flux_integralEv data wf site dimension full kind shape
          last.1 last.2 epsilon positive free U support testMeasurable
  have bound := primitive.le.trans
    ((canonical_copied_angular_le_massEv data wf site full kind shape geometry epsilon free
      U V paid).trans (canonical_copied_angular_gaussian_event_bound data wf site full kind shape
        geometry epsilon gamma a b free V D vSupport vPrevious
          (fun child nonzero => clocks child (vNonzero _ nonzero)) E measurableE vEvent))
  refine ⟨bound, ?_⟩
  exact (Section92ActualCanonicalCThreeNativeEvent.canonical_kept_gaussian_inventory_step
    data wf site dimension full kind shape geometry freeTree next epsilon gamma a b positive
    gammaPositive C finiteC free U measurableU support previous clocks).2

end

/-! ## The actual fold node -/

section FoldNode

variable {target : MoleculeData} {dimension : ℕ}

/-- **(B) at the actual fold node.**  HUB's `normal_c_kept_gaussian_inventory_step`
with the extra event support of THIS current: the per-node cost is the event
chart mass at the current free state times `C`. -/
theorem normal_c_kept_gaussian_inventory_event_step
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 → parent ∈ E)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence) :
    let mass := canonicalEventMass R.data R.wf site R.full kind shape geometry epsilon free E
      gamma a b
    let value := (current.afterKept R (Finset.univ.erase site)
      (.normalC site kind shape geometry) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ ((mass * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase site)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ value ≠ ⊤ := by
  intro mass value
  have measurableU : Measurable (fun parent =>
      current.lift (fun _ original => G original) scalar parent) :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks (child : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence)
      (nonzero : current.lift (fun _ original => G original) scalar
        (recoverOriginalCutPair R.data R.wf (Finset.univ.erase site) dimension (free, child)) ≠ 0)
      (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.Atom) :
      child.2 atom ∈ Set.Ioo a b := by
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time R.data R.wf
      (Finset.univ.erase site) (free, child) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf site atom] at sameClock
    exact sameClock ▸ clock scalar _ nonzero
  have estimate := canonical_kept_gaussian_inventory_event_step (data := R.data) (wf := R.wf)
    (site := site) positiveDimension R.full kind shape geometry next.1 next.2
      epsilon gamma a b positive gammaPositive C finiteC free
        (fun parent => current.lift (fun _ original => G original) scalar parent)
          measurableU (supported scalar) (previous scalar) clocks E measurableE (event scalar)
  refine ⟨estimate.1.trans_eq ?_, estimate.2⟩
  dsimp only [mass]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- **(B) at the actual fold node, uniform form.**  A bound `K` of the event
chart mass, uniform in the current free state, gives HUB's per-node format
with the state-independent cost `K * C`. -/
theorem normal_c_kept_gaussian_inventory_event_step_uniform
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 → parent ∈ E)
    (K : ℝ≥0∞) (finiteK : K ≠ ⊤)
    (tube : ∀ free : Definition73AllEdgeRealAssociatedVariables dimension
        (R.peel (Finset.univ.erase site)).data.incidence,
      canonicalEventMass R.data R.wf site R.full kind shape geometry epsilon free E gamma a b ≤ K)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence) :
    let Cnext := K * C
    let value := (current.afterKept R (Finset.univ.erase site)
      (.normalC site kind shape geometry) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase site)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro Cnext value
  have estimate := normal_c_kept_gaussian_inventory_event_step R site kind shape geometry next
    current positiveDimension epsilon gamma a b positive gammaPositive C finiteC G measurableG
    measurableCurrent supported previous clock E measurableE event scalar free
  refine ⟨estimate.1.trans ?_, ENNReal.mul_ne_top finiteK finiteC, estimate.2⟩
  apply ENNReal.div_le_div_right
  exact mul_le_mul' (mul_le_mul' (tube free) le_rfl) le_rfl

end FoldNode

end Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEvent
