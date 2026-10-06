module

public import Boltzmann.HardSphere.Section5MixedWordAssemblyComparison
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.CanonicalCReductionUniqueness
public import Boltzmann.Molecule.ActualCReductionIncidenceComparison
public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates

/-!
# The actual deleted mixed word compared with its original C molecule

Both actual C reductions are constructed on the SAME assembled physical
path. The existing all-O state transport and trajectory equality retain
every original particle; the established physical incidence comparison is
then applicable without an assumed target history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} (tau : PositiveLayerWidth) {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau.1)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

/-- The original actual C coordinates construct an actual reduction of
its named C assembly, recovering the complete original coordinates. -/
theorem originalCAssembly_actualReduction
    (domain : reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain base.1.data.layers tau) :
    ∃ actual : AssociatedTopologicalReduction base.1.data epsilon (originalCAssembly base reduction) tau.1,
      actual.lineParticleEquiv = Identity.equivFin ∧
      actual.absoluteClockEdgePhase = reduction.absoluteClockEdgePhase ∧
      actual.absoluteClockAtomTimes = reduction.absoluteClockAtomTimes := by
  let state := (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes)
  let presentations := base.1.wellFormed.definition73AtomBranchPresentationFamily
  have regular := reduction.absoluteClock_regularContact_of_isCMolecule presentations base.1.isCMolecule
  have distinct : Function.Injective state.2 := by
    intro first second equal
    apply reduction.eventTime_injective_of_isCMolecule base.1.isCMolecule
    apply NNReal.coe_injective
    exact add_right_cancel equal
  have inverse :
      (definition73AllEdgeClockOriginMeasurableEquiv reduction.realClockOrigin).symm state =
        (reduction.localClockEdgePhase, fun atom => (reduction.events.eventTime atom : ℝ)) := by
    apply Prod.ext
    · funext edge
      change Kinetic.freeTransport reduction.realClockOrigin
        (Kinetic.freeTransport (-reduction.realClockOrigin) (reduction.localClockEdgePhase edge)) = _
      rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
    · funext atom
      exact add_sub_cancel_right _ _
  have built :
      let shifted := (definition73AllEdgeClockOriginMeasurableEquiv reduction.realClockOrigin).symm state
      ∃ actual : AssociatedTopologicalReduction base.1.data epsilon
        (base.1.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin shifted.1 shifted.2) tau.1,
        actual.lineParticleEquiv = Identity.equivFin ∧
        actual.absoluteClockEdgePhase = reduction.absoluteClockEdgePhase ∧
        actual.absoluteClockAtomTimes = reduction.absoluteClockAtomTimes := by
    refine ⟨base.1.wellFormed.definition73AssembledGeneralAssociatedReduction
      reduction.dimension_at_least_two reduction.lowestLayerPositive Identity.equivFin presentations tau
      reduction.epsilon_pos state regular domain distinct, ?_, ?_, ?_⟩
    · exact base.1.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
        reduction.dimension_at_least_two reduction.lowestLayerPositive Identity.equivFin presentations tau
        reduction.epsilon_pos state regular domain distinct
    · exact base.1.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
        reduction.dimension_at_least_two reduction.lowestLayerPositive Identity.equivFin presentations tau
        reduction.epsilon_pos state regular domain distinct
    · exact base.1.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        reduction.dimension_at_least_two reduction.lowestLayerPositive Identity.equivFin presentations tau
        reduction.epsilon_pos state regular domain distinct
  dsimp only at built
  rw [inverse] at built
  exact built

private theorem transported_lineParticle
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {dimension particles otherParticles : ℕ} {radius : ℝ} {width : ℝ≥0}
    {sourceGamma : RawTrajectory dimension particles} {targetGamma : RawTrajectory dimension otherParticles}
    {particleMap : Fin particles ≃ Fin otherParticles}
    (conjugate : TrajectoryConjugate sourceGamma targetGamma particleMap)
    (targetWF : target.WellFormed)
    (actual : AssociatedTopologicalReduction source radius sourceGamma width)
    (line : source.incidence.Line) :
    (actual.isoTransport iso conjugate targetWF).lineParticle (iso.incidenceIso.lineEquiv line) =
      particleMap (actual.lineParticle line) := by
  let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    iso conjugate targetWF actual (source.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
    (actual.isoTransport iso conjugate targetWF).segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle, iso.incidenceIso.lineOfEdge_map] at moved
  have owner : source.incidence.lineOfEdge edge = line :=
    actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  rw [owner] at moved
  exact moved

/-- Original physical names on the terminal C molecule, read through the
SAME complete deletion. The target's native enumeration is irrelevant. -/
def originalWordTerminalParticles :
    (deletion (originalEventWord base G times injective schedule)
      (originalWordKinds base G times injective schedule) ell).target.incidence.Line ≃
        Fin base.1.data.incidence.lineCount :=
  (deletion (originalEventWord base G times injective schedule)
    (originalWordKinds base G times injective schedule) ell).deletion.lineEquiv.symm.trans
      (physicalCollisionWordLineEquivIdentity (originalEventWord base G times injective schedule)).symm

/-- Construct the actual all-O terminal reduction on the ORIGINAL C
assembly. This is a constructed physical identification, not a supplied
same-history or particle-alignment premise. -/
theorem originalWordTerminal_actualReduction
    (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))
    (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
      times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (contacts : ∀ overlap : G, Precollisional epsilon
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.firstEdge)))
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.secondEdge))))
    (nongrazing : ∀ overlap : G, HasNoGrazingContact epsilon (gamma (times (Sum.inr overlap))))
    (interior : ∀ event, times event ∈ Set.Ioo 0 tau.1) :
    let word := originalEventWord base G times injective schedule
    let kinds := originalWordKinds base G times injective schedule
    let deleted := deletion word kinds ell
    let state := originalWordAssociatedState base G reduction schedule times injective
    ∃ actual : AssociatedTopologicalReduction deleted.target epsilon (originalCAssembly base reduction) tau.1,
      (∀ line, actual.lineParticle line = originalWordTerminalParticles base G schedule times injective line) ∧
      actual.absoluteClockAtomTimes = (deleted.deletion.definition73RealAssociatedStateTransport state).2 := by
  let word := originalEventWord base G times injective schedule
  let kinds := originalWordKinds base G times injective schedule
  let source := data word kinds ell
  let deleted := deletion word kinds ell
  let state := originalWordAssociatedState base G reduction schedule times injective
  let labels := (physicalCollisionWordLineEquivIdentity word).symm
  let presentations := originalWordPresentations base G schedule times injective
  have regular := originalWordAssociatedState_regular base G reduction schedule times injective
    cOrdered cTimes named contacts nongrazing (fun overlap => (interior (Sum.inr overlap)).2.le)
  have domain := originalWordAssociatedState_timeDomain base G tau reduction schedule times injective interior
  have distinct := originalWordAssociatedState_time_injective base G tau reduction schedule times injective
  let targetState := deleted.deletion.definition73RealAssociatedStateTransport state
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let targetPresentations := deleted.deletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := deleted.deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state regular targetPresentations
  have targetDomain := deleted.deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state domain
  have targetDistinct := deleted.deletion.injective_definition73RealAssociatedStateTransport_times state distinct
  have targetLowest : 1 ≤ deleted.target.layers.bounds.ellLo := by
    rw [← deleted.deletion.bounds_eq]
    exact base.1.layer_positive
  let actual := deleted.deletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction
    reduction.dimension_at_least_two targetLowest targetLabels targetPresentations tau reduction.epsilon_pos
    targetState targetRegular targetDomain targetDistinct
  have targetNamed := deleted.deletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
    reduction.dimension_at_least_two targetLowest targetLabels targetPresentations tau reduction.epsilon_pos
    targetState targetRegular targetDomain targetDistinct
  have targetTimes := deleted.deletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
    reduction.dimension_at_least_two targetLowest targetLabels targetPresentations tau reduction.epsilon_pos
    targetState targetRegular targetDomain targetDistinct
  have origins : (((deleted.target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) =
      reduction.realClockOrigin := by
    rw [deleted.deletion.definition73LocalClockOrigin_eq]
    simp only [AssociatedTopologicalReduction.realClockOrigin, base.1.lowestLayer_eq]
    rfl
  let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((deleted.target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState
  let targetGamma := deleted.deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
    targetLabels targetShifted.1 targetShifted.2
  have conjugate : TrajectoryConjugate targetGamma (originalCAssembly base reduction)
      (finCongr deleted.deletion.lineCount_eq).symm := by
    intro query particle
    have equality := deleted.deletion.definition73LocalClockAssembledTrajectory_eq
      labels presentations tau state regular domain
    have sameOrigin : (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) =
        reduction.realClockOrigin := by
      simp only [AssociatedTopologicalReduction.realClockOrigin, base.1.lowestLayer_eq]
      rfl
    rw [sameOrigin] at equality
    have reader := congrFun (congrFun equality query) ((finCongr deleted.deletion.lineCount_eq).symm particle)
    rw [Equiv.apply_symm_apply] at reader
    change _ = originalWordLocalAssembly base G reduction schedule times injective query _ at reader
    rw [originalWordLocalAssembly_eq_originalCAssembly base G reduction schedule times injective
      cOrdered cTimes named interior] at reader
    dsimp only [targetGamma, targetShifted]
    rw [origins]
    exact reader
  let moved := actual.isoTransport (MoleculeDataIso.refl deleted.target) conjugate deleted.deletion.target_wellFormed
  refine ⟨moved, ?_, ?_⟩
  · intro line
    have reader := transported_lineParticle (MoleculeDataIso.refl deleted.target) conjugate
      deleted.deletion.target_wellFormed actual line
    change moved.lineParticle line = (finCongr deleted.deletion.lineCount_eq).symm
      (actual.lineParticleEquiv line) at reader
    rw [targetNamed] at reader
    exact reader.trans (by
      change (finCongr deleted.deletion.lineCount_eq).symm
        (finCongr deleted.deletion.lineCount_eq (labels (deleted.deletion.lineEquiv.symm line))) = _
      rw [Equiv.symm_apply_apply]
      rfl)
  · exact targetTimes

/-- On the physical fixed-marking carrier, the actual deleted C molecule
is the ORIGINAL base up to exact data isomorphism. The same physical
particle map and every original event clock accompany the isomorphism. -/
theorem originalWordTerminal_dataIso
    (fullBase : base.1.data.IsFull)
    (noLinks : base.1.data.incidence.linkCount = 0)
    (roots : ∀ line, base.1.data.layers.IsRootLine line)
    (baseDomain : reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain base.1.data.layers tau)
    (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))
    (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
      times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (contacts : ∀ overlap : G, Precollisional epsilon
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.firstEdge)))
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.secondEdge))))
    (nongrazing : ∀ overlap : G, HasNoGrazingContact epsilon (gamma (times (Sum.inr overlap))))
    (interior : ∀ event, times event ∈ Set.Ioo 0 tau.1) :
    let word := originalEventWord base G times injective schedule
    let kinds := originalWordKinds base G times injective schedule
    let deleted := deletion word kinds ell
    let state := originalWordAssociatedState base G reduction schedule times injective
    ∃ iso : MoleculeDataIso deleted.target base.1.data,
      (∀ line, Identity.equivFin (iso.incidenceIso.lineEquiv line) =
        originalWordTerminalParticles base G schedule times injective line) ∧
      (∀ atom, reduction.absoluteClockAtomTimes (iso.incidenceIso.atomEquiv atom) =
        (deleted.deletion.definition73RealAssociatedStateTransport state).2 atom) := by
  let word := originalEventWord base G times injective schedule
  let kinds := originalWordKinds base G times injective schedule
  let deleted := deletion word kinds ell
  let labels : Fin base.1.data.incidence.lineCount ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let chain := creationChain word kinds ell labels
  have targetFull := deleted.deletion.target_isFull (full word kinds ell)
  have targetNoLinks : deleted.target.incidence.linkCount = 0 := chain.linkCount_eq_start.symm
  have targetRoots (line : deleted.target.incidence.Line) : deleted.target.layers.IsRootLine line := by
    obtain ⟨original, rfl⟩ := chain.lineToStartEquiv.surjective line
    exact (chain.isRootLine_iff original).mp rfl
  have targetLow : deleted.target.layers.bounds.ellLo = ell := by
    rw [← deleted.deletion.bounds_eq]
    rfl
  have targetHigh : deleted.target.layers.bounds.ellHi = ell := by
    rw [← deleted.deletion.bounds_eq]
    rfl
  have bounds : deleted.target.layers.bounds = base.1.data.layers.bounds := by
    cases hs : deleted.target.layers.bounds with
    | mk lo hi nonempty =>
      cases ht : base.1.data.layers.bounds with
      | mk otherLo otherHi otherNonempty =>
        have baseLow := base.1.lowestLayer_eq
        have baseHigh := base.1.highestLayer_eq
        simp only [hs] at targetLow targetHigh
        simp only [ht] at baseLow baseHigh
        congr <;> omega
  let links : deleted.target.incidence.Link ≃ base.1.data.incidence.Link :=
    Identity.equivFin.trans ((finCongr (targetNoLinks.trans noLinks.symm)).trans Identity.equivFin.symm)
  obtain ⟨original, originalNamed, _originalPhases, originalTimes⟩ :=
    originalCAssembly_actualReduction base tau reduction baseDomain
  obtain ⟨actual, actualNamed, actualTimes⟩ := originalWordTerminal_actualReduction
    base G tau reduction schedule times injective cOrdered cTimes named contacts nongrazing interior
  obtain ⟨rawIso, physical, clocks, _linkReader⟩ := exists_actualFullC_incidenceIso actual original
    deleted.deletion.target_isCMolecule base.1.isCMolecule targetFull fullBase bounds
    (originalWordTerminalParticles base G schedule times injective) Identity.equivFin actualNamed
    (fun line => congrArg (fun chart => chart line) originalNamed) links
  have layerValue (layer : AtomLayer deleted.target.layers.bounds) : layer.1 = ell := by
    have lower := layer.lower_le
    have upper := layer.le_upper
    omega
  have baseLayerValue (layer : AtomLayer base.1.data.layers.bounds) : layer.1 = ell := by
    have lower := layer.lower_le
    have upper := layer.le_upper
    simp only [base.1.lowestLayer_eq] at lower
    simp only [base.1.highestLayer_eq] at upper
    omega
  let iso : MoleculeDataIso deleted.target base.1.data := {
    incidenceIso := rawIso
    bounds_eq := bounds
    atomLayer_map := fun atom => (baseLayerValue _).trans (layerValue _).symm
    startLayer_map := fun line => (baseLayerValue _).trans (layerValue _).symm
    finishLayer_map := fun line => by rw [roots, targetRoots]; rfl
    linkEnds_map := fun link => by
      have bound := (Identity.equivFin link).isLt
      change (Identity.equivFin link).val < deleted.target.incidence.linkCount at bound
      omega }
  refine ⟨iso, physical, ?_⟩
  intro atom
  rw [← originalTimes, ← actualTimes]
  change (original.events.eventTime (rawIso.atomEquiv atom) : ℝ) + original.realClockOrigin =
    (actual.events.eventTime atom : ℝ) + actual.realClockOrigin
  rw [clocks atom]
  congr 1
  exact congrArg (fun band : LayerBounds => ((band.ellLo : ℝ) - 1) * (tau.1 : ℝ)) bounds.symm

/-- The actual original natural particle names, with no numerical
renumbering by the mixed word's finite carrier. -/
def originalPhysicalLabels : Fin base.1.data.incidence.lineCount ↪ ℕ :=
  Identity.equivFin.symm.toEmbedding.trans (definition510BaseLineLabeling base).toEmbedding

/-- The proved terminal data isomorphism retains every original natural
particle label, hence gives the exact physical labeled base isomorphism. -/
def terminalPhysicalIsoOfDataIso
    (word : List {pair : Fin base.1.data.incidence.lineCount × Fin base.1.data.incidence.lineCount // pair.1 ≠ pair.2})
    (kinds : Fin word.length → AtomKind)
    (iso : MoleculeDataIso (deletion word kinds ell).target base.1.data)
    (physical : ∀ line, Identity.equivFin (iso.incidenceIso.lineEquiv line) =
      (physicalCollisionWordLineEquivIdentity word).symm ((deletion word kinds ell).deletion.lineEquiv.symm line)) :
    PhysicalLabeledMoleculeIso (terminal word kinds ell (originalPhysicalLabels base))
      (definition510BaseLabeledMolecule base) where
  dataIso := iso
  label_map line := by
    have same := congrArg (Identity.equivFin : base.1.data.incidence.Line ≃ _).symm (physical line)
    rw [Equiv.symm_apply_apply] at same
    change (definition510BaseLineLabeling base) (iso.incidenceIso.lineEquiv line) = _
    rw [same]
    rfl

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
