module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.AssociatedReductionIsoTransport
public import Boltzmann.Molecule.Definition73AssembledCompletedBeforeHistory
public import Boltzmann.Molecule.AllLineAtomPrefixSubmoleculeRealization
public import Boltzmann.Molecule.AllLineAtomPrefixClassification
public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsReduction
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73LocalClockRebaseDomain

/-!
# Actual relative prefix geometry retaining original end statuses

The genuine all-line atom prefix keeps inherited fixed/free ends and every
original empty particle line. Its regular restricted state constructs an
auxiliary reduction of width equal to the actual query. Only the displayed
layers are then changed to the original local layers. The auxiliary clamp
is proved inactive from the same original atoms' strict time windows and
the query's upper endpoint. The original clock shift applies to phases and times.
No fullness or consumed-free-end assumption is imposed on the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317ActualRelativePrefix
open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private def clippedLayers (data : MoleculeData) (ell : ℕ) (positive : 1 ≤ ell) :
    LayerData data.incidence where
  bounds := ⟨1, ell, positive⟩
  atomLayer atom := ⟨min ell ((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1), by
    change _ ∈ Finset.Icc 1 ell
    rw [Finset.mem_Icc]
    omega⟩
  startLayer _ := ⟨1, by change 1 ∈ Finset.Icc 1 ell; simp [positive]⟩
  finishLayer _ := .rootSentinel

private def clippedData (data : MoleculeData) (ell : ℕ) (positive : 1 ≤ ell) : MoleculeData :=
  ⟨data.incidence, clippedLayers data ell positive, data.links⟩

private theorem clippedData_wellFormed {data : MoleculeData} (wf : data.WellFormed)
    (ell : ℕ) (positive : 1 ≤ ell) : (clippedData data ell positive).WellFormed where
  linePathWellFormed := wf.linePathWellFormed
  atomsHaveTwoTopPorts := wf.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wf.atomsHaveTwoBottomPorts
  parentAcyclic := wf.parentAcyclic
  layerWellFormed := {
    parentLayersMonotone := by
      intro parent child relation
      have original := wf.layerWellFormed.parentLayersMonotone relation
      change min ell (_ - _ + 1) ≤ min ell (_ - _ + 1)
      omega
    atomsWithinLifespans := by
      intro atom line _
      constructor
      · change 1 ≤ min ell (_ - _ + 1)
        omega
      · trivial }
  initialLinkWellFormed := {
    linkEnds_injective := wf.linkEnds_injective
    ellLo_eq_one := fun _ => rfl
    endpoints_start_at_one := fun _ _ _ => rfl }

private theorem clippedOne_layer (data : MoleculeData) (atom : data.incidence.Atom) :
    ((clippedData data 1 (by omega)).layers.atomLayer atom).1 = 1 := by
  change min 1 (_ - _ + 1) = 1
  omega

private def relayerSubmolecule {ambient data : MoleculeData} {selected : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient data selected) (ell : ℕ) (positive : 1 ≤ ell) :
    AtomSubmoleculeRealization ambient (clippedData data ell positive) selected where
  ambientWellFormed := r.ambientWellFormed
  targetWellFormed := clippedData_wellFormed r.targetWellFormed ell positive
  atomEquiv := r.atomEquiv
  edgeEquiv := r.edgeEquiv
  portEquiv := r.portEquiv
  lineSource := r.lineSource
  atomKind_map := r.atomKind_map
  edgeForm_map := r.edgeForm_map
  portEdge_map := r.portEdge_map
  portAtom_map := r.portAtom_map
  portSide_map := r.portSide_map
  lineOfEdge_map := r.lineOfEdge_map
  serialAt_map_iff := r.serialAt_map_iff

private theorem zeroClock {d : ℕ} {raw : RawIncidence}
    (state : Definition73AllEdgeRealAssociatedVariables d raw) :
    (definition73AllEdgeClockOriginMeasurableEquiv 0).symm state = state := by
  apply Prod.ext
  · funext edge
    change Kinetic.freeTransport 0 (state.1 edge) = state.1 edge
    exact Kinetic.freeTransport_zero _
  · funext atom
    exact sub_zero _

private theorem clipped_single_domain {d : ℕ} {data : MoleculeData}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (query : PositiveLayerWidth)
    (times : ∀ atom, 0 < state.2 atom ∧ state.2 atom < (query.1 : ℝ))
    (ordered : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    state.2 ∈ definition73RealAssociatedTimeDomain (clippedData data 1 (by omega)).layers query := by
  refine ⟨?_, ordered⟩
  intro atom
  change ((((clippedData data 1 (by omega)).layers.atomLayer atom).1 : ℝ) - 1) *
      (query.1 : ℝ) < state.2 atom ∧
    state.2 atom < (((clippedData data 1 (by omega)).layers.atomLayer atom).1 : ℝ) * (query.1 : ℝ)
  simpa only [clippedOne_layer, Nat.cast_one, sub_self, zero_mul, one_mul] using times atom

private theorem exists_singleReduction {d : ℕ} {data : MoleculeData}
    (wf : data.WellFormed) (hd : 2 ≤ d)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (ordered : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent)
    (injective : Function.Injective state.2)
    (query : PositiveLayerWidth)
    (times : ∀ atom, 0 < state.2 atom ∧ state.2 atom < (query.1 : ℝ)) :
    ∃ r : AssociatedTopologicalReduction (clippedData data 1 (by omega)) epsilon
        (wf.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) query.1,
      (∀ atom, (r.events.eventTime atom : ℝ) = state.2 atom) ∧
      ∀ (segment : data.incidence.MaximalOvSegment) (edge : data.incidence.Edge),
        edge ∈ segment.1 →
          (r.segmentPieceEquiv segment).1.particle = labels (data.incidence.lineOfEdge edge) := by
  let auxiliary := clippedData data 1 (by omega)
  let awf : auxiliary.WellFormed := clippedData_wellFormed wf 1 (by omega)
  have domain := clipped_single_domain state query times ordered
  let r := awf.definition73AssembledGeneralAssociatedReduction hd (by exact Nat.le_refl 1)
    labels presentations query he state regular domain injective
  have zero : ((auxiliary.layers.bounds.ellLo : ℝ) - 1) * (query.1 : ℝ) = 0 := by
    simp only [auxiliary, clippedData, clippedLayers, Nat.cast_one, sub_self, zero_mul]
  have same : awf.linePathWellFormed.definition73AssembledTrajectory labels
      ((definition73AllEdgeClockOriginMeasurableEquiv
        (((auxiliary.layers.bounds.ellLo : ℝ) - 1) * (query.1 : ℝ))).symm state).1
      ((definition73AllEdgeClockOriginMeasurableEquiv
        (((auxiliary.layers.bounds.ellLo : ℝ) - 1) * (query.1 : ℝ))).symm state).2 =
      wf.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2 := by
    rw [zero, zeroClock]
    rfl
  refine ⟨r.trajectoryCast same, ?_, ?_⟩
  · intro atom
    rw [AssociatedTopologicalReduction.trajectoryCast_events_eventTime]
    exact (awf.definition73AssembledGeneralAssociatedReduction_eventTime hd (by exact Nat.le_refl 1)
      labels presentations query he state regular domain injective atom).trans (by rw [zero, sub_zero])
  · intro segment edge member
    refine (AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle same r segment).trans ?_
    exact (awf.definition73AssembledGeneralAssociatedReduction_segmentPieceEquiv_spec hd
      (by exact Nat.le_refl 1) labels presentations query he state regular domain injective
      segment edge member).1

private theorem clipped_time {data : MoleculeData} (atom : data.incidence.Atom)
    (ell : ℕ) (positive : 1 ≤ ell) (tau query time : ℝ≥0)
    (window : (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau ≤ time ∧
      time ≤ (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau)
    (bounded : time ≤ query) :
    time ∈ prescribedLayerTimeWindow (clippedData data ell positive) tau query
      ((clippedData data ell positive).layers.atomLayer atom) := by
  let k := (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1
  have prev : k - 1 = (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo := by
    simp only [k, Nat.add_sub_cancel]
  change time ∈ (if min ell k < ell then
      Icc (((min ell k - 1 : ℕ) : ℝ≥0) * tau) (((min ell k : ℕ) : ℝ≥0) * tau)
    else Icc (((ell - 1 : ℕ) : ℝ≥0) * tau) query)
  by_cases early : min ell k < ell
  · rw [ite_eq_left early]
    have unclipped : min ell k = k := by omega
    rw [unclipped, prev]
    exact window
  · rw [ite_eq_right early]
    have lowerIndex : ell - 1 ≤ k - 1 := by omega
    have lower : (((ell - 1 : ℕ) : ℝ≥0) * tau) ≤ (((k - 1 : ℕ) : ℝ≥0) * tau) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast lowerIndex) (show 0 ≤ tau from bot_le)
    rw [prev] at lower
    exact ⟨lower.trans window.1, bounded⟩

private theorem cast_piece_particle {d N : ℕ} {gamma : RawTrajectory d N}
    {first last : ℝ≥0} (same : first = last) (piece : MaximalTrajectoryLinearPiece gamma first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same)) piece).1.particle =
      piece.1.particle := by
  subst last
  rfl

private theorem exists_completedClippedReduction {d : ℕ} {data : MoleculeData}
    (wf : data.WellFormed) (hd : 2 ≤ d)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (ordered : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent)
    (injective : Function.Injective state.2) (query : PositiveLayerWidth)
    (times : ∀ atom, 0 < state.2 atom ∧ state.2 atom < (query.1 : ℝ))
    (tau : PositiveLayerWidth)
    (windows : ∀ atom,
      (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) < state.2 atom ∧
      state.2 atom < (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ))
    (ell : ℕ) (positive : 1 ≤ ell)
    (band : InCompletedPrescribedLayerBand ell tau.1 query.1) :
    ∃ r : CompletedPrescribedTopologicalReduction (clippedData data ell positive) epsilon
        (wf.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) tau.1 query.1,
      ∀ (segment : data.incidence.MaximalOvSegment) (edge : data.incidence.Edge),
        edge ∈ segment.1 →
          (r.segmentPieceEquiv segment).1.particle = labels (data.incidence.lineOfEdge edge) := by
  obtain ⟨r, clocks, owners⟩ := exists_singleReduction wf hd labels presentations he state
    regular ordered injective query times
  have horizon : associatedTransportTime (clippedData data 1 (by omega)) query.1 = query.1 := by
    simp only [associatedTransportTime, associatedLayerCount, clippedData, clippedLayers,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have layerTimes (atom : data.incidence.Atom) : r.events.eventTime atom ∈
      prescribedLayerTimeWindow (clippedData data ell positive) tau.1 query.1
        ((clippedData data ell positive).layers.atomLayer atom) := by
    apply clipped_time atom ell positive tau.1 query.1
    · constructor
      · exact_mod_cast (by simpa only [clocks atom] using (windows atom).1.le :
          (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) ≤
            (r.events.eventTime atom : ℝ))
      · exact_mod_cast (by simpa only [clocks atom] using (windows atom).2.le :
          (r.events.eventTime atom : ℝ) ≤
            (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ))
    · exact_mod_cast (by simpa only [clocks atom] using (times atom).2.le :
        (r.events.eventTime atom : ℝ) ≤ (query.1 : ℝ))
  let completed := r.toCompletedPrescribedWithLayers (clippedLayers data ell positive) data.links
    tau.1 query.1 rfl tau.2 horizon (clippedData_wellFormed wf ell positive) band layerTimes
  refine ⟨completed, ?_⟩
  intro segment edge member
  dsimp only [completed]
  rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_segmentPieceEquiv]
  exact (cast_piece_particle horizon _).trans (owners segment edge member)

/-- The actual regular associated state supplies the FULL relative geometric
prefix at every positive completed band. Original fixed ends, empty lines,
links and the original local-clock origin are retained. No fullness or
lowest-layer-one premise is required. -/
theorem regularState_geometricPrefix {d : ℕ} {data : MoleculeData}
    (wf : data.WellFormed) (onlyC : data.IsCMolecule) (hd : 2 ≤ d)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (injective : Function.Injective state.2)
    (query : PositiveLayerWidth) (ell : ℕ) (positive : 1 ≤ ell)
    (band : InCompletedPrescribedLayerBand ell tau.1 query.1) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let r := wf.definition73AssembledGeneralAssociatedReduction hd lowest labels
      presentations tau he state regular domain injective
    Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
      (restrictTrajectory
        (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) query.1)
      (r.completedBefore query.1) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let source := wf.definition73AssembledGeneralAssociatedReduction hd lowest labels
    presentations tau he state regular domain injective
  let selected := source.completedBefore query.1
  have closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected :=
    source.completedBefore_descendant_closed query.1
  let prefixData := data.allLineAtomPrefixOriginalBoundsMolecule wf selected closed
  let prefixWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf selected closed
  let restricted := data.allLineAtomPrefixRealAssociatedState wf selected shifted
  let readers := data.allLineAtomPrefixBranchPresentationFamily selected presentations
  have shiftedRegular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using regular atom
  have restrictedRegular : ∀ atom,
      restricted ∈ (readers atom).definition73RegularContactStateSet epsilon :=
    data.allLineAtomPrefixRealAssociatedState_regular wf selected presentations epsilon shifted
      (fun atom _ => shiftedRegular atom)
  have ordered : ∀ parent child, prefixData.incidence.Parent parent child →
      restricted.2 child < restricted.2 parent := by
    intro parent child relation
    have old := domain.2 _ _
      (data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
    exact sub_lt_sub_right old origin
  have shiftedInjective : Function.Injective shifted.2 := by
    intro first second equal
    apply injective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  have restrictedInjective : Function.Injective restricted.2 :=
    data.allLineAtomPrefixRealAssociatedState_time_injective wf selected shifted shiftedInjective
  have times (atom : prefixData.incidence.Atom) :
      0 < restricted.2 atom ∧ restricted.2 atom < (query.1 : ℝ) := by
    let original := (data.allLineAtomPrefixAtomEquivIdentity selected).symm atom
    exact ⟨(definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau state domain original.1).2.1,
      (wf.mem_definition73AssembledGeneralAssociatedReduction_completedBefore_iff hd lowest labels
        presentations tau he state regular domain injective query.1 original.1).mp original.2⟩
  have windows (atom : prefixData.incidence.Atom) :
      (((prefixData.layers.atomLayer atom).1 - prefixData.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) <
        restricted.2 atom ∧ restricted.2 atom <
          (((prefixData.layers.atomLayer atom).1 - prefixData.layers.bounds.ellLo + 1 : ℕ) : ℝ) *
            (tau.1 : ℝ) :=
    (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau state domain
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1).1
  have retainedLayers (atom : prefixData.incidence.Atom) :
      (prefixData.layers.atomLayer atom).1 - prefixData.layers.bounds.ellLo + 1 ≤ ell := by
    by_contra outside
    have index : ell ≤ (prefixData.layers.atomLayer atom).1 - prefixData.layers.bounds.ellLo := by
      omega
    have scaled : (ell : ℝ) * (tau.1 : ℝ) ≤
        (((prefixData.layers.atomLayer atom).1 - prefixData.layers.bounds.ellLo : ℕ) : ℝ) *
          (tau.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast index) (NNReal.coe_nonneg _)
    have upper : (query.1 : ℝ) ≤ (ell : ℝ) * (tau.1 : ℝ) := by
      exact_mod_cast band.2.2
    exact (not_lt_of_ge upper) ((scaled.trans_lt (windows atom).1).trans (times atom).2)
  obtain ⟨reduction, owners⟩ := exists_completedClippedReduction prefixWF hd labels readers he
    restricted restrictedRegular ordered restrictedInjective query times tau windows ell positive band
  have history := wf.definition73AssembledGeneralAssociatedReduction_completedBefore_history
    hd lowest labels presentations tau he state regular domain injective query.1
  change Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels _ selected
  apply Or.inr
  change ∃ candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory
        (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) query.1))
      tau.1 query.1, Nonempty (CompletedPrescribedCandidateSubmoleculeRealization labels candidate selected)
  rw [← history]
  let candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (data.allLineAtomPrefixAssembledTrajectory wf selected closed labels shifted) tau.1 query.1 := {
    data := clippedData prefixData ell positive
    isCMolecule := data.allLineAtomPrefixOriginalBoundsMolecule_isCMolecule wf selected closed onlyC
    reduction := reduction }
  let sub := relayerSubmolecule
    (data.allLineAtomPrefixOriginalBoundsSubmoleculeRealization wf selected closed) ell positive
  refine ⟨candidate, ⟨{
    lineRealization := { lineEquiv := Equiv.refl _, particleLabel_map := ?_ }
    submoleculeRealization := sub
    ambientLowestLayerPositive := lowest
    atomLayer_map := ?_
    atomIncidentLine_map := by intro line; rfl }⟩⟩
  · intro segment
    exact owners segment _ (candidate.data.incidence.firstEdge_mem_segment
      candidate.reduction.moleculeWellFormed.linePathWellFormed segment)
  · intro atom
    change min ell
      (((data.allLineAtomPrefixOriginalBoundsLayerData selected).atomLayer
        (data.allLineAtomPrefixAtomEquivIdentity selected atom)).1 - data.layers.bounds.ellLo + 1) = _
    rw [data.allLineAtomPrefixOriginalBoundsLayerData_atomLayer_naming]
    apply min_eq_right
    have bound := retainedLayers (data.allLineAtomPrefixAtomEquivIdentity selected atom)
    change (((data.allLineAtomPrefixOriginalBoundsLayerData selected).atomLayer
      (data.allLineAtomPrefixAtomEquivIdentity selected atom)).1 -
        data.layers.bounds.ellLo + 1) ≤ ell at bound
    simpa only [data.allLineAtomPrefixOriginalBoundsLayerData_atomLayer_naming] using bound

end
end Boltzmann.Molecule.Definition317ActualRelativePrefix
