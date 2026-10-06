module

public import Boltzmann.HardSphere.Section14ActualOriginalBodySupportedCandidateReadback
public import Boltzmann.HardSphere.Section5CreationTraceOriginalIncidence
public import Boltzmann.HardSphere.Section5CreationTraceOriginalPairs
public import Boltzmann.HardSphere.Section5OriginalSourceFlowBridge
public import Boltzmann.HardSphere.Section5TracePaperClusterSupport
public import Boltzmann.HardSphere.Section5CanonicalContactIdentity
public import Boltzmann.Molecule.Definition73AllODeletionLiteralBottomWeight
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory
public import Boltzmann.Molecule.ComponentRestrictionInitialLinkFactor
public import Boltzmann.Molecule.AssociatedReductionOverlapPair
public import Boltzmann.Molecule.Section5ActualPieceTimeCell

/-!
# Original O atoms read their natural contacts on weak BODY support

The source is the original scheduled regular joint measure restricted to
the complete real time domain, times ordinary untouched-complement volume.
Its physical initial chart is the literal inverse bottom-clock chart of
the BODY-supported candidate reader. Complete O deletion and complete
component restriction preserve the original bottom coordinates. Pure-C
regular-state uniqueness identifies those coordinates with every actual
component BODY witness, including all atom clocks and original pieces.

An original O event then reads its actual incoming pieces through the
creation trace's unordered original-edge tag. The BODY-supported closed
trajectory theorem identifies its physical precollision with the composed
component pair. This proves only the natural `EdgePrecollisionAt` event;
it asserts neither the old O interaction nor acceptance of its truncation
guard. The consumer is the ALprime extra-contact exclusion of old O clocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

private def oldOOrigin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private def oldOPhysicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (oldOOrigin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def oldOAmbientInitial {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (oldOPhysicalInitial M tau input.1, input.2)

private def oldOAssembly {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d M.molecule.data.incidence.lineCount :=
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (oldOOrigin (ell := ell) tau)).symm state
  M.molecule.wellFormed.linePathWellFormed.definition73AssembledTrajectory
    Identity.equivFin shifted.1 shifted.2

private theorem inverse_component_bottom_edge
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    (restriction.edgeEquiv.symm
      (restriction.targetWellFormed.lineEndWellFormed.bottomEndOf line).1).1 =
      (restriction.sourceWellFormed.lineEndWellFormed.bottomEndOf
        (restriction.lineEquiv.symm line).1).1 := by
  have mapped := restriction.bottomEndOf_map (restriction.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at mapped
  have edges := congrArg Subtype.val mapped
  rw [restriction.bottomEndEquiv_edge] at edges
  have decoded := congrArg (fun edge => (restriction.edgeEquiv.symm edge).1) edges
  rw [Equiv.symm_apply_apply] at decoded
  exact decoded

private theorem transported_original_bottom
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (line : M.molecule.data.incidence.Line) :
    (trace.allODeletion.definition73RealAssociatedStateTransport state).1
      (base.1.wellFormed.lineEndWellFormed.bottomEndOf (trace.allODeletion.lineEquiv line)).1 =
      state.1 (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
  rw [trace.allODeletion.definition73BottomEndOf_lineEquiv]
  have bottom := trace.allODeletion.definition73BottomPhaseRestriction_stateTransport_of_regular
    presentations epsilon state regular
  exact (congrFun bottom
    (trace.allODeletion.bottomEndEquiv (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line))).trans
    (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : base.1.data.incidence.BottomEnd => PhasePoint d)
      trace.allODeletion.bottomEndEquiv (definition73BottomEndPhaseRestriction state.1)
      (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line))

private theorem original_component_label
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (line : ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Line) :
    ((definition55CanonicalIndexedComponentFamily base).component index).particleLabel line =
      ⟨M.molecule.labels (trace.allODeletion.lineEquiv.symm
        ((definition55Canonical_componentRestriction base index).lineEquiv.symm line).1),
        definition510CreationTrace_labelBounds M trace _⟩ := by
  have component := definition55Canonical_componentLineLabel base index
    ((definition55Canonical_componentRestriction base index).lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at component
  have source := trace.label_allODeletion_lineEquiv
    (trace.allODeletion.lineEquiv.symm
      ((definition55Canonical_componentRestriction base index).lineEquiv.symm line).1)
  rw [Equiv.apply_symm_apply] at source
  exact component.trans (Subtype.ext source.symm)

private theorem actual_component_coordinates
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d N)
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (nativeInitial : canonicalPhysicalInput M (definition510CreationTrace_labelBounds M trace) initial = gamma 0)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :
    (definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
      (trace.allODeletion.definition73RealAssociatedStateTransport
        (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) =
      ((witnesses index).reduction.absoluteClockEdgePhase,
        (witnesses index).reduction.absoluteClockAtomTimes) := by
  let C := (definition55CanonicalIndexedComponentFamily base).component index
  let restriction := definition55Canonical_componentRestriction base index
  let state := (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let transported := trace.allODeletion.definition73RealAssociatedStateTransport state
  let pulled := restriction.pullbackAllEdgeRealAssociatedState transported
  let localPresentations := C.wellFormed.definition73AtomBranchPresentationFamily
  have transportedRegular := trace.allODeletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state regular base.1.wellFormed.definition73AtomBranchPresentationFamily
  have pulledRegular : ∀ atom, pulled ∈
      (localPresentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    exact (restriction.definition73RegularContactStateSet_pullback_iff
      (localPresentations atom)
      (base.1.wellFormed.definition73AtomBranchPresentationFamily
        (restriction.atomEquiv.symm atom).1) transported epsilon).mpr (transportedRegular _)
  have sameBottom : definition73BottomEndPhaseRestriction pulled.1 =
      definition73BottomEndPhaseRestriction (witnesses index).reduction.absoluteClockEdgePhase := by
    funext bottom
    obtain ⟨line, rfl⟩ := C.wellFormed.lineEndWellFormed.lineEquivBottomEnd.surjective bottom
    let sourceLine := trace.allODeletion.lineEquiv.symm (restriction.lineEquiv.symm line).1
    change transported.1 (restriction.edgeEquiv.symm
        (C.wellFormed.lineEndWellFormed.bottomEndOf line).1).1 =
      (witnesses index).reduction.absoluteClockEdgePhase
        (C.wellFormed.lineEndWellFormed.bottomEndOf line).1
    rw [inverse_component_bottom_edge]
    have read := transported_original_bottom base M trace presentations epsilon state regular sourceLine
    simp only [sourceLine, Equiv.apply_symm_apply] at read
    rw [read]
    dsimp only [state]
    rw [r.absoluteClockEdgePhase_bottomEndOf_eq_initial,
      (witnesses index).reduction.absoluteClockEdgePhase_bottomEndOf_eq_initial]
    rw [← r.lineParticleEquiv_apply, named,
      ← (witnesses index).reduction.lineParticleEquiv_apply,
      (witnesses index).lineParticleEquiv_eq]
    rw [← nativeInitial, canonicalPhysicalInput_line, moleculePartialTrajectory_zero_line,
      original_component_label base M trace index line]
    congr 1
    change -(((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) =
      -(((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    rw [M.lowestLayer_eq, C.lowestLayer_eq]
  exact C.wellFormed.parentAcyclic.definition73AtomLinearization.eq_of_regularContact_of_bottomEndPhase_eq
    C.wellFormed.linePathWellFormed localPresentations epsilon sameBottom pulledRegular
    ((witnesses index).reduction.absoluteClock_regularContact_of_isCMolecule localPresentations C.isCMolecule)

private theorem actual_component_local_time
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
    {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (coordinates : ∀ index,
      (definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
        (trace.allODeletion.definition73RealAssociatedStateTransport
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) =
        ((witnesses index).reduction.absoluteClockEdgePhase,
          (witnesses index).reduction.absoluteClockAtomTimes))
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (atom : ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Atom) :
    ((witnesses index).reduction.events.eventTime atom : ℝ) =
      (r.events.eventTime (trace.allODeletion.cAtomEquiv.symm
        ⟨((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1,
          base.1.isCMolecule _⟩).1 : ℝ) := by
  have same := congrFun (congrArg Prod.snd (coordinates index)) atom
  have transported := trace.allODeletion.definition73RealAssociatedStateTransport_clockOrigin_symm_atomTime
    (d := d) 0 (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
    ((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1
  change (trace.allODeletion.definition73RealAssociatedStateTransport
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)).2
      ((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1 - 0 =
    r.absoluteClockAtomTimes (trace.allODeletion.cAtomEquiv.symm
      ⟨((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1,
        base.1.isCMolecule _⟩).1 - 0 at transported
  simp only [sub_zero] at transported
  change (trace.allODeletion.definition73RealAssociatedStateTransport
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)).2
      ((definition55Canonical_componentRestriction base index).atomEquiv.symm atom).1 =
    (witnesses index).reduction.absoluteClockAtomTimes atom at same
  rw [transported] at same
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
    AssociatedTopologicalReduction.realClockOrigin, M.lowestLayer_eq,
    ((definition55CanonicalIndexedComponentFamily base).component index).lowestLayer_eq] at same
  exact (add_right_cancel same).symm

private theorem source_piece_original_edge_cell
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau)
    (edge : M.molecule.data.incidence.Edge) (query : ℝ≥0)
    (member : query ∈ (r.segmentPieceEquiv
      (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.times) :
    query ∈ definition73EdgeTimeCell
      (fun atom => (r.events.eventTime
        (trace.allODeletion.cAtomEquiv.symm ⟨atom, base.1.isCMolecule atom⟩).1 : ℝ))
      (trace.edgeToBase edge) := by
  let segment := M.molecule.data.incidence.maximalOvSegmentOf edge
  have mapEq : definition57AllODeletionEdgeMap trace.allODeletion = trace.edgeToBase :=
    trace.chain.allODeletionEdgeMap_eq_edgeToStart base.1.isCMolecule
  have mappedMember := definition57AllODeletion_mem_cSkeletonEdgeEquiv
    trace.allODeletion segment (M.molecule.data.incidence.mem_maximalOvSegmentOf edge)
  rw [mapEq] at mappedMember
  have mappedSegment := base.1.data.incidence.eq_maximalOvSegmentOf_of_mem
    (trace.allODeletion.cSkeletonEdgeEquiv segment) mappedMember
  constructor
  · intro atom incident
    let original := trace.allODeletion.cAtomEquiv.symm ⟨atom, base.1.isCMolecule atom⟩
    have mapped := (base.1.isCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      (trace.edgeToBase edge) atom .top).mpr incident
    have incidence : (trace.allODeletion.cSkeletonEdgeEquiv segment).IncidentAtOnSide
        (trace.allODeletion.cAtomEquiv original).1 .top := by
      rw [mappedSegment, Equiv.apply_symm_apply]
      exact mapped
    have originalIncidence := (trace.allODeletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment original .top).mp incidence
    have touch := r.collision_incidence original segment .top originalIncidence
    have bound := (r.segmentPieceEquiv segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
      r.trajectoryAdmissible (r.events.collisionEquiv original) touch query member
    rw [← r.events.collision_time original] at bound
    exact NNReal.coe_lt_coe.mpr bound
  · intro atom incident
    let original := trace.allODeletion.cAtomEquiv.symm ⟨atom, base.1.isCMolecule atom⟩
    have mapped := (base.1.isCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      (trace.edgeToBase edge) atom .bottom).mpr incident
    have incidence : (trace.allODeletion.cSkeletonEdgeEquiv segment).IncidentAtOnSide
        (trace.allODeletion.cAtomEquiv original).1 .bottom := by
      rw [mappedSegment, Equiv.apply_symm_apply]
      exact mapped
    have originalIncidence := (trace.allODeletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment original .bottom).mp incidence
    have touch := r.collision_incidence original segment .bottom originalIncidence
    have bound := (r.segmentPieceEquiv segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
      (r.events.collisionEquiv original) touch query member
    rw [← r.events.collision_time original] at bound
    exact NNReal.coe_le_coe.mpr bound

private theorem original_edge_actual_component_piece
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
    {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (coordinates : ∀ index,
      (definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
        (trace.allODeletion.definition73RealAssociatedStateTransport
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) =
        ((witnesses index).reduction.absoluteClockEdgePhase,
          (witnesses index).reduction.absoluteClockAtomTimes))
    (edge : M.molecule.data.incidence.Edge) (query : ℝ≥0) (bounded : query ≤ tau.1)
    (member : query ∈ (r.segmentPieceEquiv
      (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.times) :
    query ∈ ((witnesses (definition510Equation527ComponentIndexOfEdge
      (definition55CanonicalIndexedComponentFamily base) (trace.edgeToBase edge))).reduction.segmentPieceEquiv
      ((componentMolecule base (trace.edgeToBase edge)).data.incidence.maximalOvSegmentOf
        (componentEdge base (trace.edgeToBase edge)))).1.times := by
  let index := definition510Equation527ComponentIndexOfEdge
    (definition55CanonicalIndexedComponentFamily base) (trace.edgeToBase edge)
  let restriction := definition55Canonical_componentRestriction base index
  let times : Definition73RealAtomTimes base.1.data.incidence := fun atom =>
    (r.events.eventTime (trace.allODeletion.cAtomEquiv.symm ⟨atom, base.1.isCMolecule atom⟩).1 : ℝ)
  have originalCell := source_piece_original_edge_cell base M trace r edge query member
  have localCell := (restriction.pullbackAllEdgeRealAssociatedState_edgeTimeCell_iff
    (fun _ => (0 : PhasePoint d), times) (componentEdge base (trace.edgeToBase edge)) query).mpr
      (by simpa only [restriction, index, componentEdge, Equiv.symm_apply_apply, times]
        using originalCell)
  have localTimes : (restriction.pullbackAllEdgeRealAssociatedState
      (fun _ => (0 : PhasePoint d), times)).2 =
      fun atom => ((witnesses index).reduction.events.eventTime atom : ℝ) := by
    funext atom
    exact (actual_component_local_time base M trace r witnesses coordinates index atom).symm
  rw [localTimes] at localCell
  apply ((witnesses index).reduction.mem_segmentPiece_iff_originalTimeCell
    (componentEdge base (trace.edgeToBase edge)) query ?_).mpr
  · exact ⟨componentEdge base (trace.edgeToBase edge),
      (componentMolecule base (trace.edgeToBase edge)).data.incidence.mem_maximalOvSegmentOf _, localCell⟩
  · rwa [(componentMolecule base (trace.edgeToBase edge)).associatedTransportTime_eq]

private theorem component_product_line_read
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (initial : Definition51FullConfiguration d N) (query : ℝ≥0)
    (index : Definition55ComponentLabel k)
    (line : (family.component index).data.incidence.Line) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial
      ((family.component index).particleLabel line) =
      moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial query
        (Identity.equivFin line) := by
  obtain ⟨native, rfl⟩ := (definition46ParticleLabelEquivFin k).symm.surjective index
  change ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial
      ((family.componentAtFin native).particleLabel line) =
    moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin native) initial query
      (Identity.equivFin line)
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma family.particleSubsets
    query initial native _ ((family.componentAtFin native).particleLabel_mem line)]
  change subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin native).particleSet
      (definition51RestrictConfiguration _ initial) query
      ((Fintype.equivFin (Definition51SubsetLabel (family.componentAtFin native).particleSet))
        ⟨(family.componentAtFin native).particleLabel line, _⟩) =
    subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin native).particleSet
      (definition51RestrictConfiguration _ initial) query
      ((family.componentAtFin native).lineToSubsetIndexEquiv (Identity.equivFin line))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Definition53OneLayerCMolecule.particleLabel]

private theorem source_product_original_edge_read
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N) (query : ℝ≥0)
    (edge : M.molecule.data.incidence.Edge) :
    physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma initial query
      (Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge)) =
    moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base (trace.edgeToBase edge))
      initial query (Identity.equivFin
        ((componentMolecule base (trace.edgeToBase edge)).data.incidence.lineOfEdge
          (componentEdge base (trace.edgeToBase edge)))) := by
  have owner : trace.allODeletion.lineEquiv (M.molecule.data.incidence.lineOfEdge edge) =
      base.1.data.incidence.lineOfEdge (trace.edgeToBase edge) := by
    rw [trace.allODeletion_lineEquiv]
    exact Definition510CreationTrace.lineToStartEquiv_lineOfEdge trace.chain edge
  have labels :
      ((definition510CreationTrace_carrierBoundary M trace).ambient.lineLabelEquiv
        (M.molecule.data.incidence.lineOfEdge edge)).1 =
      base.1.particleLabel (base.1.data.incidence.lineOfEdge (trace.edgeToBase edge)) := by
    apply Subtype.ext
    exact ((definition510CreationTrace_carrierBoundary M trace).ambient.label_eq _).trans
      ((trace.label_allODeletion_lineEquiv _).trans
        (congrArg (fun line => (base.1.particleLabel line).1) owner))
  unfold physicalClusterProductTrajectory
  rw [Equiv.symm_apply_apply, labels,
    creationTrace_clusterProduct_eq_components base M trace hd positive Lambda Gamma query initial,
    ← componentEdge_particleLabel base (trace.edgeToBase edge)]
  exact component_product_line_read hd positive Lambda Gamma
    (definition55CanonicalIndexedComponentFamily base) initial query _ _

private theorem oldO_incoming_piece_member
    {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau)
    (atom : M.molecule.data.incidence.OAtom) (edge : M.molecule.data.incidence.Edge)
    (incident : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1 .bottom edge) :
    r.events.eventTime atom.1 ∈
      (r.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.times := by
  apply (r.mem_segmentPiece_iff_originalTimeCell edge (r.events.eventTime atom.1) (by
    rw [r.events.overlap_time atom]
    exact (r.overlapTime_mem_associatedWindow atom).2)).mpr
  refine ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, ?_, ?_⟩
  · intro child top
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order
      ⟨edge, M.molecule.wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence incident top,
        incident, top⟩)
  · intro other bottom
    have same := M.molecule.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide bottom incident
    subst other
    exact le_rfl

private theorem oldO_natural_contact
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N)
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (nativeInitial : canonicalPhysicalInput M (definition510CreationTrace_labelBounds M trace) initial = gamma 0)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (sameTrajectory : Set.EqOn gamma
      (physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma initial) (Set.Icc 0 tau.1))
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (atom : M.molecule.data.incidence.OAtom) :
    EdgePrecollisionAt (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom).1)
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge)
      (r.events.eventTime atom.1) := by
  let branch := presentations atom.1
  let first := M.molecule.data.incidence.portEdge branch.bottomFirst
  let second := M.molecule.data.incidence.portEdge branch.bottomSecond
  let tag := (trace.canonicalTargetOAtomEquivSet atom).1
  let query := r.events.eventTime atom.1
  have horizon : associatedTransportTime M.molecule.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have bounded : query ≤ tau.1 := by
    have bound := (r.overlapTime_mem_associatedWindow atom).2
    rwa [← r.events.overlap_time atom, horizon] at bound
  have queryIn : query ∈ Set.Icc 0 tau.1 := ⟨zero_le, bounded⟩
  have coordinates := actual_component_coordinates base M trace hd positive Lambda Gamma tau initial
    r named nativeInitial presentations regular witnesses
  have firstMember := oldO_incoming_piece_member M r atom first
    (RawIncidence.edgeAtAtomOnBottom_portEdge branch.bottomFirst_mem)
  have secondMember := oldO_incoming_piece_member M r atom second
    (RawIncidence.edgeAtAtomOnBottom_portEdge branch.bottomSecond_mem)
  have firstPiece := original_edge_actual_component_piece base M trace r witnesses coordinates
    first query bounded firstMember
  have secondPiece := original_edge_actual_component_piece base M trace r witnesses coordinates
    second query bounded secondMember
  obtain ⟨normal, overlap⟩ := r.exists_overlapAtPair_incomingPieceParticles branch atom.2
  have precollision := overlap.precollisional.2
  rw [r.segmentPiece_particle_eq_lineParticle, r.segmentPiece_particle_eq_lineParticle,
    ← r.lineParticleEquiv_apply, ← r.lineParticleEquiv_apply, named] at precollision
  have firstRead := (congrFun (sameTrajectory queryIn)
      (Identity.equivFin (M.molecule.data.incidence.lineOfEdge first))).trans
    (source_product_original_edge_read base M trace hd positive Lambda Gamma initial query first)
  have secondRead := (congrFun (sameTrajectory queryIn)
      (Identity.equivFin (M.molecule.data.incidence.lineOfEdge second))).trans
    (source_product_original_edge_read base M trace hd positive Lambda Gamma initial query second)
  rw [firstRead, secondRead] at precollision
  have pairRead : Sym2.mk (trace.edgeToBase first) (trace.edgeToBase second) =
      Sym2.mk tag.firstEdge tag.secondEdge := by
    have selected := trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom
    have pair : definition510OAtomBottomEdgePair M.molecule.data.incidence
        M.molecule.wellFormed.atomsHaveTwoBottomPorts atom = Sym2.mk first second := by
      exact definition510OAtomBottomEdgePair_eq_pair M.molecule.data.incidence
        M.molecule.wellFormed.atomsHaveTwoBottomPorts
        atom
        ⟨branch.bottomFirst, branch.bottomSecond, branch.bottomFirst_ne_second, branch.bottomPortsAt_eq_pair⟩
    rw [pair, Sym2.map_mk] at selected
    exact selected
  rcases Sym2.eq_iff.mp pairRead with direct | swapped
  · rcases direct with ⟨firstEq, secondEq⟩
    rw [firstEq] at firstPiece precollision
    rw [secondEq] at secondPiece precollision
    refine ⟨queryIn, firstPiece, secondPiece, ?_⟩
    rw [Definition53DisjointMoleculePair.edgeParticlePair,
      particlePairPrecollisionalAt_distinctParticlePair_iff]
    refine ⟨normal, ?_, ?_⟩
    · apply (possibleOverlapMolecules base tag).unionLabelEquivFin.injective.ne
      exact (possibleOverlapMolecules base tag).firstLabelInUnion_ne_secondLabelInUnion _ _
    · rw [composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_secondEdgeParticle]
      exact precollision
  · rcases swapped with ⟨firstEq, secondEq⟩
    rw [firstEq] at firstPiece precollision
    rw [secondEq] at secondPiece precollision
    refine ⟨queryIn, secondPiece, firstPiece, ?_⟩
    rw [Definition53DisjointMoleculePair.edgeParticlePair,
      particlePairPrecollisionalAt_distinctParticlePair_iff]
    refine ⟨-normal, ?_, ?_⟩
    · apply (possibleOverlapMolecules base tag).unionLabelEquivFin.injective.ne
      exact (possibleOverlapMolecules base tag).firstLabelInUnion_ne_secondLabelInUnion _ _
    · rw [composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_secondEdgeParticle]
      exact precollisionalAtNormal_swap_neg precollision

/-- On ONE original whole-domain joint-input conull set, every original
O atom reads its natural contact at its original absolute clock on one
genuine canonical component BODY witness family. The actual untouched
complement and all bottom coordinates remain in the physical initial chart.
No old interaction or truncation-guard acceptance is asserted. -/
theorem ae_originalRegular_BODY_oldO_naturalContact
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {overlapSchedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G overlapSchedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (linearization : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((linearization.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      let initial := oldOAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input
      clusterSupportIndicator M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau.1 initial ≠ 0 →
      ∃ witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial,
      ∀ atom : M.molecule.data.incidence.OAtom,
        ∃ time : ℝ≥0,
          (time : ℝ) + ((ell : ℝ) - 1) * (tau.1 : ℝ) = input.1.2 atom.1 ∧
          EdgePrecollisionAt (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom).1)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) time := by
  let joint := linearization.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  letI : SFinite joint := linearization.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have regularAE : ∀ᵐ state ∂joint.restrict domain,
      ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    ae_restrict_of_ae (linearization.ae_definition73ScheduledRegularJointMeasure_contact
      M.molecule.wellFormed.linePathWellFormed presentations epsilon)
  have distinctAE : ∀ᵐ state ∂joint.restrict domain, Function.Injective state.2 := by
    rw [ae_restrict_iff' measurableDomain, ae_iff]
    simpa only [domain, Set.mem_ofPred_eq, Classical.not_imp] using
      linearization.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
        M.molecule.wellFormed.linePathWellFormed presentations (by omega : 0 < d)
        positive M.molecule.data.layers tau
  have states : ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
      ∂((joint.restrict domain).prod volume),
      ((∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
        Function.Injective input.1.2) ∧ input.1 ∈ domain :=
    Measure.quasiMeasurePreserving_fst.ae
      ((regularAE.and distinctAE).and (ae_restrict_mem measurableDomain))
  have body := ae_originalRegular_BODY_supported_trajectory M trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace) hd positive Lambda Gamma tau linearization presentations
  filter_upwards [states, body] with input qualifications body
  dsimp only
  intro active
  have componentEvents : ∀ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index)
          (oldOAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input) := by
    rw [creationTrace_clusterSupport_eq_components base M trace] at active
    intro index
    have nonzero := Finset.prod_ne_zero_iff.mp active index (Finset.mem_univ index)
    by_contra absent
    exact nonzero (ite_eq_right absent)
  let witnesses := fun index => Classical.choice (componentEvents index)
  refine ⟨witnesses, ?_⟩
  intro atom
  obtain ⟨⟨regular, distinct⟩, domainMember⟩ := qualifications
  have originalDomain : input.1.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau := domainMember
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm input.1
  let gamma : RawTrajectory d M.molecule.data.incidence.lineCount :=
    M.molecule.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin shifted.1 shifted.2
  let r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction hd lowest Identity.equivFin
      presentations tau positive input.1 regular originalDomain distinct
  have named : r.lineParticleEquiv = Identity.equivFin :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
  have phases : r.absoluteClockEdgePhase = input.1.1 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
      hd lowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
  have times : r.absoluteClockAtomTimes = input.1.2 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      hd lowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
  have rRegular : ∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
    rw [phases, times]
    exact regular
  have initialized : gamma 0 = oldOPhysicalInitial M tau input.1 := by
    have read := M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_initialConfiguration
      hd lowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
    simpa only [gamma, shifted, oldOPhysicalInitial, oldOOrigin, M.lowestLayer_eq] using read
  have nativeInitial : canonicalPhysicalInput M (definition510CreationTrace_labelBounds M trace)
      (oldOAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input) = gamma 0 := by
    have chart := congrArg Prod.fst ((canonicalProductCoordinates M
      (definition510CreationTrace_labelBounds M trace) d).apply_symm_apply
      (oldOPhysicalInitial M tau input.1, input.2))
    exact ((canonicalProductCoordinates_fst M (definition510CreationTrace_labelBounds M trace) _).symm.trans
      chart).trans initialized.symm
  have assemblySame : gamma = oldOAssembly M tau input.1 := by
    simp only [gamma, shifted, oldOAssembly, oldOOrigin, M.lowestLayer_eq]
  have sameTrajectory : Set.EqOn gamma
      (physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma
        (oldOAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input)) (Set.Icc 0 tau.1) := by
    rw [assemblySame]
    exact body active
  refine ⟨r.events.eventTime atom.1, ?_, ?_⟩
  · have clock := congrFun times atom.1
    simpa only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
      AssociatedTopologicalReduction.realClockOrigin, M.lowestLayer_eq] using clock
  · exact oldO_natural_contact base M trace hd positive Lambda Gamma tau
      (oldOAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input)
      r named nativeInitial presentations rRegular sameTrajectory witnesses atom

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
