module

public import Boltzmann.HardSphere.Section14ActualOriginalOAtomNaturalContactReadback
public import Boltzmann.HardSphere.Section14ActualOriginalExtraContactInsertionQualifications
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.HardSphere.Section5ActualPossibleOverlapChronology
public import Boltzmann.Molecule.ActualContactORegularExtensionMajorant

/-!
# Original ALprime failures produce qualified extra contacts

The original scheduled regular joint measure and the untouched complement
are retained. On weak BODY support a zero literal ALprime product supplies
its own genuine positive interaction and natural contact. Uniform actual
contact regularity is pulled back through the true all-bottom clock chart.
The original C collision pair and the natural old-O reader exclude every
old clock. Original maximal pieces then supply the original two edges,
their cells, strict upper endpoints and strict incoming radius condition.
No old interaction, truncation guard or trajectory matching is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators InnerProductSpace

noncomputable section

private def origin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private def physicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (origin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def ambientInitial {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (physicalInitial M tau input.1, input.2)

private def assembly {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d M.molecule.data.incidence.lineCount :=
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (origin (ell := ell) tau)).symm state
  M.molecule.wellFormed.linePathWellFormed.definition73AssembledTrajectory
    Identity.equivFin shifted.1 shifted.2

private def originNN {ell : ℕ} (tau : PositiveLayerWidth) : ℝ≥0 :=
  ((ell - 1 : ℕ) : ℝ≥0) * tau.1

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have allTwo : ∀ j : Fin 2, j = 0 ∨ j = 1 :=
    Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  exact allTwo i

private theorem originNN_coe {ell : ℕ} (positive : 1 ≤ ell)
    (tau : PositiveLayerWidth) : (originNN (ell := ell) tau : ℝ) = origin (ell := ell) tau := by
  simp only [originNN, origin, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub positive, Nat.cast_one]

private theorem assembly_horizon {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : ℝ≥0) : associatedTransportTime M.molecule.data tau = tau := by
  simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq, M.highestLayer_eq,
    Nat.sub_self, zero_add, Nat.cast_one, one_mul]

private theorem original_bottom_clock_preserving {raw : RawIncidence} {d : ℕ} (origin : ℝ) :
    MeasurePreserving (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) volume := by
  have law := measurePreserving_definition73BottomClockOriginMeasurableEquiv
    (M := raw) (d := d) origin
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem original_productCoordinates_preserving {N ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (d : ℕ) :
    MeasurePreserving (canonicalProductCoordinates M bounds d) volume
      ((volume : Measure (Configuration d M.molecule.data.incidence.lineCount)).prod
        (volume : Measure (Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))) := by
  have law := canonicalProductCoordinates_measurePreserving M bounds d
  have same : canonicalComplementLabelFintype
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) =
      Boltzmann.Combinatorics.FiniteUndirectedMultigraph.keptVertexFintype
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem ambientInitial_quasiMeasurePreserving {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (ambientInitial M bounds (d := d) tau)
      (((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume) volume := by
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let bottom := fun state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  letI : SFinite joint := schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have law := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    M.molecule.wellFormed.linePathWellFormed presentations epsilon domain measurableDomain
  have same : Fintype.ofFinite M.molecule.data.incidence.BottomEnd =
      Subtype.fintype M.molecule.data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  have bottomQMP : MeasureTheory.QuasiMeasurePreserving bottom (joint.restrict domain) volume := by
    refine ⟨measurable_definition73BottomEndPhaseRestriction.comp measurable_fst, ?_⟩
    rw [law]
    exact Measure.absolutelyContinuous_restrict
  let chart := (definition73BottomClockOriginMeasurableEquiv
    (M := M.molecule.data.incidence) (d := d) (origin (ell := ell) tau)).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d)
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) M.molecule.wellFormed.lineEndWellFormed Identity.equivFin).comp
      ((original_bottom_clock_preserving (raw := M.molecule.data.incidence) (d := d)
        (origin (ell := ell) tau)).symm
          (definition73BottomClockOriginMeasurableEquiv (origin (ell := ell) tau)))
  have physicalQMP := preserving.quasiMeasurePreserving.comp bottomQMP
  have productQMP := MeasureTheory.QuasiMeasurePreserving.prodMap physicalQMP (MeasurePreserving.id
    (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))).quasiMeasurePreserving
  exact ((original_productCoordinates_preserving M bounds d).symm
    (canonicalProductCoordinates M bounds d)).quasiMeasurePreserving.comp productQMP

private theorem ae_any_originalReduction_contactRegular {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d M.molecule.data.incidence.lineCount)
        (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = Identity.equivFin →
        ∀ query ≤ tau.1,
          HasNoGrazingContact epsilon (gamma query) ∧ HasUniqueContactPair epsilon (gamma query) := by
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest Identity.equivFin presentations schedule]
    with initial selectedHistory
  intro gamma r initialized named query bounded
  obtain ⟨outside, _actual, _actualNamed, _domain, same⟩ := selectedHistory gamma r initialized named
  let labels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning labels)
  let input := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  obtain ⟨certificate, nongrazing, unique, _bound⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd positive (section5CausalReplayGoverning labels) input outside
  have selected : realization.trajectory input = certificate.trajectory :=
    (realization.extendTrajectory_eq_certificate _ outside).trans
      (realization.trajectory_unique input outside certificate).symm
  let particles := finCongr deleted.deletion.lineCount_eq
  have read (particle : Fin M.molecule.data.incidence.lineCount) :
      certificate.trajectory query (particles particle) = gamma query particle := by
    have original := same query ((assembly_horizon M tau.1).symm ▸ bounded) particle
    change realization.trajectory input query (particles particle) = gamma query particle at original
    rw [selected] at original
    exact original
  constructor
  · intro first second active
    have mappedActive : ActiveContact epsilon (certificate.trajectory query)
        (particles first) (particles second) := by
      refine ⟨particles.injective.ne active.1, ?_⟩
      simpa only [read] using active.2
    have nonzero := nongrazing query mappedActive
    simpa only [contactNormalVelocityScalar, read] using nonzero
  · intro first second third fourth different otherDifferent contact otherContact
    have result := unique query (particles first) (particles second) (particles third) (particles fourth)
      (particles.injective.ne different) (particles.injective.ne otherDifferent)
      (by simpa only [read] using contact) (by simpa only [read] using otherContact)
    rcases result with direct | swapped
    · exact Or.inl ⟨particles.injective direct.1, particles.injective direct.2⟩
    · exact Or.inr ⟨particles.injective swapped.1, particles.injective swapped.2⟩

private theorem strictContact_of_readers {d K : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (configuration : Configuration d K) (first second : Fin K) (different : first ≠ second)
    (phases : PhasePoint d × PhasePoint d) (clock : ℝ)
    (firstRead : configuration first = Kinetic.freeTransport clock phases.1)
    (secondRead : configuration second = Kinetic.freeTransport clock phases.2)
    (contact : Precollisional epsilon (configuration first) (configuration second))
    (nongrazing : HasNoGrazingContact epsilon configuration) :
    clock ∈ definition73IncomingTimes (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
      ‖phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)‖ = epsilon := by
  obtain ⟨normal, pre⟩ := contact
  have scalarNonzero := nongrazing ⟨different, contactAtNormal_dist positive.le pre.1⟩
  have coefficientNonzero :=
    (contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero positive
      configuration first second normal pre.1).not.mp scalarNonzero
  have scalarNegative : contactNormalVelocityScalar configuration first second < 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient configuration first second normal pre.1]
    exact mul_neg_of_pos_of_neg positive (lt_of_le_of_ne pre.2 coefficientNonzero)
  have relative : phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2) = epsilon • normal := by
    have equation := pre.1.1
    rw [firstRead, secondRead] at equation
    calc
      _ = (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2) := by module
      _ = _ := equation
  constructor
  · rw [contactNormalVelocityScalar, firstRead, secondRead] at scalarNegative
    change ⟪phases.1.2 - phases.2.2,
      (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2)⟫_ℝ < 0 at scalarNegative
    change ⟪phases.1.2 - phases.2.2, phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)⟫_ℝ < 0
    convert scalarNegative using 2
    module
  · rw [relative, norm_smul, pre.1.2, mul_one, Real.norm_eq_abs, abs_of_pos positive]

private theorem original_edge_at_particle {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) {epsilon : ℝ} (tau : PositiveLayerWidth)
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (particle : Fin M.molecule.data.incidence.lineCount) (time : ℝ≥0) (bounded : time ≤ tau.1) :
    ∃ edge : M.molecule.data.incidence.Edge,
      Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) = particle ∧
      time ∈ (r.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.times ∧
      time ∈ definition73EdgeTimeCell (fun atom => (r.events.eventTime atom : ℝ)) edge := by
  obtain ⟨piece, properties, _unique⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    gamma (associatedTransportTime M.molecule.data tau.1) particle time
    ((assembly_horizon M tau.1).symm ▸ bounded)
  obtain ⟨segment, represented⟩ := r.segmentPieceEquiv.surjective piece
  have member : time ∈ (r.segmentPieceEquiv segment).1.times := by
    rw [represented]
    exact properties.2
  obtain ⟨edge, edgeMember, cell⟩ :=
    r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece segment time member
  have canonical : M.molecule.data.incidence.maximalOvSegmentOf edge = segment :=
    (M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem segment edgeMember).symm
  refine ⟨edge, ?_, ?_, cell⟩
  · rw [← named, r.lineParticleEquiv_apply, ← r.segmentPiece_particle_eq_lineParticle,
      canonical, represented]
    exact properties.1
  · simpa only [canonical] using member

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

private theorem source_product_base_edge_read
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (initial : Definition51FullConfiguration d N) (query : ℝ≥0)
    (edge : base.1.data.incidence.Edge) :
    physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma initial query
      (Identity.equivFin (trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge edge))) =
    moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge)
      initial query (Identity.equivFin
        ((componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge))) := by
  let line := trace.allODeletion.lineEquiv.symm (base.1.data.incidence.lineOfEdge edge)
  have labels :
      ((definition510CreationTrace_carrierBoundary M trace).ambient.lineLabelEquiv line).1 =
        base.1.particleLabel (base.1.data.incidence.lineOfEdge edge) := by
    apply Subtype.ext
    have read := trace.label_allODeletion_lineEquiv line
    dsimp only [line] at read
    rw [Equiv.apply_symm_apply] at read
    exact ((definition510CreationTrace_carrierBoundary M trace).ambient.label_eq line).trans read
  change physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma initial query (Identity.equivFin line) = _
  unfold physicalClusterProductTrajectory
  rw [Equiv.symm_apply_apply, labels,
    creationTrace_clusterProduct_eq_components base M trace hd positive Lambda Gamma query initial,
    ← componentEdge_particleLabel base edge]
  exact component_product_line_read hd positive Lambda Gamma
    (definition55CanonicalIndexedComponentFamily base) initial query _ _

private theorem overlap_contact_on_original_assembly
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
    {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (sameTrajectory : Set.EqOn gamma
      (physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma initial) (Set.Icc 0 tau.1))
    (overlap : Definition510PossibleOverlap base)
    (context : EdgeContext hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap) initial)
    (time : ℝ≥0)
    (contact : EdgePrecollisionAt context (componentEdge base overlap.firstEdge)
      (componentEdge base overlap.secondEdge) time) :
    Precollisional epsilon
      (gamma time (Identity.equivFin (trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge overlap.firstEdge))))
      (gamma time (Identity.equivFin (trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge overlap.secondEdge)))) := by
  let baseGamma : RawTrajectory d base.1.data.incidence.lineCount := fun query particle =>
    gamma query (Identity.equivFin (trace.allODeletion.lineEquiv.symm (Identity.equivFin.symm particle)))
  have reads : ∀ (edge : base.1.data.incidence.Edge) query, query ≤ tau.1 →
      baseGamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
        moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial query
          (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge))) := by
    intro edge query bounded
    have read := (congrFun (sameTrajectory ⟨zero_le, bounded⟩)
      (Identity.equivFin (trace.allODeletion.lineEquiv.symm (base.1.data.incidence.lineOfEdge edge)))).trans
        (source_product_base_edge_read base M trace hd positive Lambda Gamma initial query edge)
    simpa only [baseGamma, Equiv.symm_apply_apply] using read
  have actual := possibleOverlap_nativeContact base reads contact
  simpa only [baseGamma, Equiv.symm_apply_apply] using actual

private theorem overlap_particles_ne
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (overlap : Definition510PossibleOverlap base) :
    Identity.equivFin (trace.allODeletion.lineEquiv.symm (base.1.data.incidence.lineOfEdge overlap.firstEdge)) ≠
      Identity.equivFin (trace.allODeletion.lineEquiv.symm (base.1.data.incidence.lineOfEdge overlap.secondEdge)) :=
  Identity.equivFin.injective.ne (trace.allODeletion.lineEquiv.symm.injective.ne overlap.firstLine_ne_secondLine)

private theorem overlap_contact_ne_C_time
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {epsilon : ℝ} (positive : 0 < epsilon) {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (overlap : Definition510PossibleOverlap base) (time : ℝ≥0)
    (pre : Precollisional epsilon
      (gamma time (Identity.equivFin (trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge overlap.firstEdge))))
      (gamma time (Identity.equivFin (trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge overlap.secondEdge)))))
    (unique : HasUniqueContactPair epsilon (gamma time))
    (atom : M.molecule.data.incidence.CAtom)
    (branch : M.molecule.data.incidence.Definition73AtomBranchPresentation atom.1) :
    time ≠ r.events.eventTime atom.1 := by
  intro same
  let first := M.molecule.data.incidence.portEdge branch.bottomFirst
  let second := M.molecule.data.incidence.portEdge branch.bottomSecond
  obtain ⟨normal, collision⟩ := r.exists_collisionAtPair_incomingPieceParticles branch atom.2
  rw [r.segmentPiece_particle_eq_lineParticle, r.segmentPiece_particle_eq_lineParticle,
    ← r.lineParticleEquiv_apply, ← r.lineParticleEquiv_apply, named, ← same] at collision
  obtain ⟨contactNormal, contactAt⟩ := pre
  have pairs := unique _ _ _ _ (overlap_particles_ne base M trace overlap)
    collision.precollisional.1 (contactAtNormal_dist positive.le contactAt.1)
    (contactAtNormal_dist positive.le collision.precollisional.2.1)
  have firstIncident := trace.edgeToBase_cIncidence atom .bottom first
    (RawIncidence.edgeAtAtomOnBottom_portEdge branch.bottomFirst_mem)
  have secondIncident := trace.edgeToBase_cIncidence atom .bottom second
    (RawIncidence.edgeAtAtomOnBottom_portEdge branch.bottomSecond_mem)
  have sameComponent : base.1.data.incidence.moleculeComponentOfEdge (trace.edgeToBase first) =
      base.1.data.incidence.moleculeComponentOfEdge (trace.edgeToBase second) :=
    (base.1.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
      (Relation.EqvGen.rel _ _
        ⟨(trace.allODeletion.cAtomEquiv atom).1, .bottom, .bottom, firstIncident, secondIncident⟩)
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine,
    definition510BaseClusterOfEdge_eq_clusterOfLine] at sameComponent
  have owner (edge : M.molecule.data.incidence.Edge) :
      trace.allODeletion.lineEquiv (M.molecule.data.incidence.lineOfEdge edge) =
        base.1.data.incidence.lineOfEdge (trace.edgeToBase edge) := by
    rw [trace.allODeletion_lineEquiv]
    exact Definition510CreationTrace.lineToStartEquiv_lineOfEdge trace.chain edge
  apply overlap.2
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine,
    definition510BaseClusterOfEdge_eq_clusterOfLine]
  change base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
      (base.1.data.incidence.lineOfEdge overlap.firstEdge) =
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
      (base.1.data.incidence.lineOfEdge overlap.secondEdge)
  rcases pairs with direct | swapped
  · have firstLine := congrArg
      (fun particle => trace.allODeletion.lineEquiv (Identity.equivFin.symm particle)) direct.1
    have secondLine := congrArg
      (fun particle => trace.allODeletion.lineEquiv (Identity.equivFin.symm particle)) direct.2
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, owner] at firstLine secondLine
    rw [firstLine, secondLine]
    exact sameComponent
  · have firstLine := congrArg
      (fun particle => trace.allODeletion.lineEquiv (Identity.equivFin.symm particle)) swapped.1
    have secondLine := congrArg
      (fun particle => trace.allODeletion.lineEquiv (Identity.equivFin.symm particle)) swapped.2
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, owner] at firstLine secondLine
    rw [firstLine, secondLine]
    exact sameComponent.symm

private theorem qualifications_of_original_contact
    {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (phases : r.absoluteClockEdgePhase = state.1)
    (clocks : r.absoluteClockAtomTimes = state.2)
    (time : ℝ≥0) (window : time ∈ Set.Ioo 0 tau.1)
    (first second : Fin M.molecule.data.incidence.lineCount) (different : first ≠ second)
    (pre : Precollisional epsilon (gamma time first) (gamma time second))
    (nongrazing : HasNoGrazingContact epsilon (gamma time))
    (eventSeparated : ∀ atom, time ≠ r.events.eventTime atom) :
    ∃ edges : Fin 2 → M.molecule.data.incidence.Edge,
      M.molecule.data.incidence.lineOfEdge (edges 0) ≠
        M.molecule.data.incidence.lineOfEdge (edges 1) ∧
      ∃ query : ℝ≥0,
        (∀ atom, (query : ℝ) ≠ state.2 atom) ∧
        ActualContactORegularExtensionMajorant.qualifiedContactAt
          M.molecule.data edges epsilon tau state query := by
  have sourceOrigin : r.realClockOrigin = origin (ell := ell) tau := by
    change ((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = _
    rw [M.lowestLayer_eq]
    rfl
  let query := time + originNN (ell := ell) tau
  have clockRead : (query : ℝ) = (time : ℝ) + r.realClockOrigin := by
    change (time : ℝ) + (originNN (ell := ell) tau : ℝ) = (time : ℝ) + r.realClockOrigin
    rw [originNN_coe M.layer_positive tau, sourceOrigin]
  obtain ⟨firstEdge, firstOwner, firstMember, firstCell⟩ :=
    original_edge_at_particle M tau r named first time window.2.le
  obtain ⟨secondEdge, secondOwner, secondMember, secondCell⟩ :=
    original_edge_at_particle M tau r named second time window.2.le
  let edges : Fin 2 → M.molecule.data.incidence.Edge := ![firstEdge, secondEdge]
  have lineDistinct : M.molecule.data.incidence.lineOfEdge firstEdge ≠
      M.molecule.data.incidence.lineOfEdge secondEdge := by
    intro same
    exact different (firstOwner.symm.trans ((congrArg Identity.equivFin same).trans secondOwner))
  have cells : ∀ i, query ∈ definition73EdgeTimeCell state.2 (edges i) := by
    intro i
    have localCell : time ∈ definition73EdgeTimeCell
        (fun atom => (r.events.eventTime atom : ℝ)) (edges i) := by
      rcases fin_two_cases i with rfl | rfl
      · exact firstCell
      · exact secondCell
    constructor
    · intro atom incident
      have boundary := localCell.1 atom incident
      have atomClock := congrFun clocks atom
      change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
      rw [clockRead, ← atomClock]
      simpa only [add_comm] using add_lt_add_right boundary r.realClockOrigin
    · intro atom incident
      have boundary := localCell.2 atom incident
      have atomClock := congrFun clocks atom
      change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
      rw [clockRead, ← atomClock]
      simpa only [add_comm] using add_le_add_right boundary r.realClockOrigin
  have separated : ∀ atom, (query : ℝ) ≠ state.2 atom := by
    intro atom equal
    apply eventSeparated atom
    apply NNReal.coe_injective
    have atomClock := congrFun clocks atom
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
    rw [clockRead] at equal
    exact add_right_cancel (equal.trans atomClock.symm)
  have upperStrict := ActualContactOInsertion.upperStrict_of_cells_of_ne
    M.molecule.data edges state.2 query cells (fun _ atom _ => separated atom)
  have firstRead : gamma time first =
      Kinetic.freeTransport (query : ℝ) (state.1 firstEdge) := by
    have read := r.eq_freeTransport_absoluteClockEdgePhase_of_mem firstEdge firstMember
    rw [r.segmentPiece_particle_eq_lineParticle, ← r.lineParticleEquiv_apply, named,
      firstOwner, phases, ← clockRead] at read
    exact read
  have secondRead : gamma time second =
      Kinetic.freeTransport (query : ℝ) (state.1 secondEdge) := by
    have read := r.eq_freeTransport_absoluteClockEdgePhase_of_mem secondEdge secondMember
    rw [r.segmentPiece_particle_eq_lineParticle, ← r.lineParticleEquiv_apply, named,
      secondOwner, phases, ← clockRead] at read
    exact read
  have strictContact := strictContact_of_readers positive (gamma time)
    first second different (state.1 firstEdge, state.1 secondEdge)
      (query : ℝ) firstRead secondRead pre nongrazing
  have newWindow : (((M.molecule.data.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (query : ℝ) ∧
      (query : ℝ) < ((M.molecule.data.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ) := by
    change ((M.molecule.data.layers.bounds.ellHi : ℝ) - 1) * (tau.1 : ℝ) < (query : ℝ) ∧
      (query : ℝ) < (M.molecule.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    rw [M.highestLayer_eq, clockRead, sourceOrigin]
    have afterReal := NNReal.coe_lt_coe.mpr window.1
    have beforeReal := NNReal.coe_lt_coe.mpr window.2
    change 0 < (time : ℝ) at afterReal
    dsimp only [origin]
    constructor <;> nlinarith
  refine ⟨edges, lineDistinct, query, separated, ?_⟩
  exact ⟨newWindow, cells, upperStrict, strictContact.1, strictContact.2⟩

/-- On the same original whole-domain joint input and its untouched
complement, weak BODY and failure of the literal full ALprime product
produce an actual contact on two different original lines at a new
absolute clock. Every old atom clock is avoided; the original strict
window, represented cells, upper endpoints, incoming sign and radius
are conclusions consumed by the genuine O-creation majorant. -/
theorem ae_originalRegular_BODY_allowedPrime_failure_qualifiedContact
    {N ell d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    (one_le_N : 1 ≤ N) (Lambda Gamma : ℕ) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base one_le_N Lambda)
    {overlapSchedule : Definition510OverlapSchedule base forest.1}
    (trace : Definition510CreationTrace base forest.1 overlapSchedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (linearization : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((linearization.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      let initial := ambientInitial M (definition510CreationTrace_labelBounds M trace) tau input
      clusterSupportIndicator M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau.1 initial ≠ 0 →
      (∏ overlap ∈ definition510PenroseAllowedPrime base one_le_N Lambda two forest,
        possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial) = 0 →
      ∃ edges : Fin 2 → M.molecule.data.incidence.Edge,
        M.molecule.data.incidence.lineOfEdge (edges 0) ≠
          M.molecule.data.incidence.lineOfEdge (edges 1) ∧
        ∃ query : ℝ≥0,
          (∀ atom, (query : ℝ) ≠ input.1.2 atom) ∧
          ActualContactORegularExtensionMajorant.qualifiedContactAt
            M.molecule.data edges epsilon tau input.1 query := by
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
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
      ∂((joint.restrict domain).prod volume),
      ((∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
        Function.Injective input.1.2) ∧ input.1 ∈ domain :=
    Measure.quasiMeasurePreserving_fst.ae
      ((regularAE.and distinctAE).and (ae_restrict_mem measurableDomain))
  have endpointAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ overlap : Definition510PossibleOverlap base,
        ∀ (context : EdgeContext hd positive Lambda Gamma tau.1
          (possibleOverlapMolecules base overlap) initial)
          (firstEdge : (possibleOverlapMolecules base overlap).first.data.incidence.Edge)
          (secondEdge : (possibleOverlapMolecules base overlap).second.data.incidence.Edge) (time : ℝ≥0),
          EdgePrecollisionAt context firstEdge secondEdge time → time ∈ Set.Ioo 0 tau.1 :=
    ae_all_iff.mpr (fun overlap => ae_edgePrecollisionAt_mem_Ioo hd positive Lambda Gamma tau.1
      (possibleOverlapMolecules base overlap))
  have sourceRegularAE := (canonicalPhysicalInput_quasiMeasurePreserving M
    (definition510CreationTrace_labelBounds M trace) d).ae
      (ae_any_originalReduction_contactRegular M trace.allODeletedCMolecule hd positive tau presentations linearization)
  have physicalAE := (ambientInitial_quasiMeasurePreserving M
    (definition510CreationTrace_labelBounds M trace) tau linearization presentations epsilon).ae
      ((ae_possibleOverlap_contact_time_injective base hd positive Lambda Gamma tau).and
        (endpointAE.and sourceRegularAE))
  have oldO := ae_originalRegular_BODY_oldO_naturalContact base M trace hd positive Lambda Gamma tau
    linearization presentations
  have body := ae_originalRegular_BODY_supported_trajectory M trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace) hd positive Lambda Gamma tau linearization presentations
  filter_upwards [states, physicalAE, oldO, body] with input qualifications physical oldContacts body
  dsimp only
  intro active failed
  obtain ⟨witnesses, oldContacts⟩ := oldContacts active
  obtain ⟨overlap, allowedMember, zeroFactor⟩ := Finset.prod_eq_zero_iff.mp failed
  have interacting : PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap
      (ambientInitial M (definition510CreationTrace_labelBounds M trace) tau input) := by
    unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator at zeroFactor
    split_ifs at zeroFactor with interaction
    · exact interaction
    · norm_num at zeroFactor
  obtain ⟨context, interaction⟩ := interacting
  obtain ⟨time, contact⟩ := interaction.naturalOverlap
  have window := physical.2.1 overlap context _ _ time contact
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
  have initialized : gamma 0 = physicalInitial M tau input.1 := by
    have read := M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_initialConfiguration
      hd lowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
    simpa only [gamma, shifted, physicalInitial, origin, M.lowestLayer_eq] using read
  have nativeInitial : canonicalPhysicalInput M (definition510CreationTrace_labelBounds M trace)
      (ambientInitial M (definition510CreationTrace_labelBounds M trace) tau input) = gamma 0 := by
    have chart := congrArg Prod.fst ((canonicalProductCoordinates M
      (definition510CreationTrace_labelBounds M trace) d).apply_symm_apply
      (physicalInitial M tau input.1, input.2))
    exact ((canonicalProductCoordinates_fst M (definition510CreationTrace_labelBounds M trace) _).symm.trans
      chart).trans initialized.symm
  have assemblySame : gamma = assembly M tau input.1 := by
    simp only [gamma, shifted, assembly, origin, M.lowestLayer_eq]
  have sameTrajectory : Set.EqOn gamma
      (physicalClusterProductTrajectory M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma
        (ambientInitial M (definition510CreationTrace_labelBounds M trace) tau input)) (Set.Icc 0 tau.1) := by
    rw [assemblySame]
    exact body active
  have pre := overlap_contact_on_original_assembly base M trace sameTrajectory overlap context time contact
  have contactRegular := physical.2.2 gamma r nativeInitial.symm named time window.2.le
  have sourceOrigin : r.realClockOrigin = origin (ell := ell) tau := by
    change ((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = _
    rw [M.lowestLayer_eq]
    rfl
  have allowedMem : overlap ∈ definition510PenroseAllowedSet base one_le_N Lambda two forest := by
    unfold definition510PenroseAllowedPrime penroseAllowedPrime at allowedMember
    exact (Finset.mem_sdiff.mp allowedMember).1
  have disjoint : Disjoint forest.1 (definition510PenroseAllowedSet base one_le_N Lambda two forest) := by
    unfold definition510PenroseAllowedSet
    exact disjoint_left_penroseAllowedSet _ _ _
  have eventSeparated : ∀ atom, time ≠ r.events.eventTime atom := by
    intro atom
    cases kind : M.molecule.data.incidence.atomKind atom with
    | C =>
        exact overlap_contact_ne_C_time base M trace positive r named overlap time pre contactRegular.2
          ⟨atom, kind⟩ (presentations atom)
    | O =>
        intro same
        let oldAtom : M.molecule.data.incidence.OAtom := ⟨atom, kind⟩
        obtain ⟨oldTime, oldClock, oldContact⟩ := oldContacts oldAtom
        have originalClock := congrFun times atom
        change (r.events.eventTime atom : ℝ) + r.realClockOrigin = input.1.2 atom at originalClock
        rw [sourceOrigin, ← same] at originalClock
        have sameTime : time = oldTime := NNReal.coe_injective
          (add_right_cancel (originalClock.trans oldClock.symm))
        have sameTag := physical.1 witnesses overlap (trace.canonicalTargetOAtomEquivSet oldAtom).1
          context (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet oldAtom).1)
          time oldTime contact oldContact sameTime
        have oldMember := (trace.canonicalTargetOAtomEquivSet oldAtom).2
        rw [← sameTag] at oldMember
        exact Finset.disjoint_left.mp disjoint oldMember allowedMem
  exact qualifications_of_original_contact M positive tau input.1 r named phases times time window
    _ _ (overlap_particles_ne base M trace overlap) pre contactRegular.1 eventSeparated

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
