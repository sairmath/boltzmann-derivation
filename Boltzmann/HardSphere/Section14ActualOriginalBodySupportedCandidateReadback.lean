module

public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory
public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73PhysicalInitialLabeledUniqueness
public import Boltzmann.Molecule.Definition73AlmostEverywhereAssembledReduction
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain

/-!
# The original regular assembly on the weak BODY support

The original whole-domain regular joint measure and untouched complement
volume pull back ordinary full physical-input exceptional sets through the
actual bottom marginal and canonical complete product chart. The existing
weak Topological cluster-product deleted-reduction producer supplies the
physical product's genuine reduction. The actual transported original
regular state supplies another reduction with the same initial coordinates
and normalized particle labels.

Uniform physical-initial uniqueness compares these two real reductions
after the actual all-O particle-count chart. Its exceptional set precedes
all BODY witnesses. The necessary conclusion is equality of the original
mixed inverse-origin assembly and the actual physical cluster product on
the closed one-layer interval. This does not assert the ordered-O or ALprime
factors, an insertion qualification, or the residual estimate (5.85).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

private def originalOrigin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private abbrev originalBoundary {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) :=
  definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective

private def originalPhysicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def originalAmbientInitial {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (originalPhysicalInitial M tau input.1, input.2)

private def originalAssembly {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d M.molecule.data.incidence.lineCount :=
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm state
  M.molecule.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin shifted.1 shifted.2

private def targetAssembly {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d deleted.target.incidence.lineCount :=
  let origin : ℝ := ((deleted.target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm
    (deleted.deletion.definition73RealAssociatedStateTransport state)
  deleted.wellFormed.linePathWellFormed.definition73AssembledTrajectory
    (deleted.deletion.transportNormalizedLineLabeling Identity.equivFin) shifted.1 shifted.2

private theorem targetAssembly_readback {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau) :
    (fun query particle => targetAssembly M deleted tau state query
      (finCongr deleted.deletion.lineCount_eq particle)) = originalAssembly M tau state := by
  have originEq : ((deleted.target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) =
      originalOrigin (ell := ell) tau := by
    simpa only [M.lowestLayer_eq, originalOrigin] using
      deleted.deletion.definition73LocalClockOrigin_eq (tau.1 : ℝ)
  have read := deleted.deletion.definition73LocalClockAssembledTrajectory_eq
    Identity.equivFin presentations tau state regular domain
  rw [M.lowestLayer_eq] at read
  simp only [targetAssembly, originEq, originalAssembly]
  exact read

private def reduction_count_cast
    {d n k : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} (same : n = k)
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction data epsilon
      (fun time particle => gamma time ((finCongr same).symm particle)) tau := by
  cases same
  exact r

private theorem reduction_count_cast_particle
    {d n k : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} (same : n = k)
    (r : AssociatedTopologicalReduction data epsilon gamma tau) (line : data.incidence.Line) :
    (reduction_count_cast same r).lineParticle line = finCongr same (r.lineParticle line) := by
  cases same
  rfl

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

private theorem originalAmbientInitial_quasiMeasurePreserving {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (originalAmbientInitial M bounds (d := d) tau)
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
    (M := M.molecule.data.incidence) (d := d) (originalOrigin (ell := ell) tau)).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d)
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) M.molecule.wellFormed.lineEndWellFormed Identity.equivFin).comp
      ((original_bottom_clock_preserving (raw := M.molecule.data.incidence) (d := d)
        (originalOrigin (ell := ell) tau)).symm
          (definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)))
  have physicalQMP := preserving.quasiMeasurePreserving.comp bottomQMP
  have productQMP := MeasureTheory.QuasiMeasurePreserving.prodMap physicalQMP (MeasurePreserving.id
    (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))).quasiMeasurePreserving
  exact ((original_productCoordinates_preserving M bounds d).symm
    (canonicalProductCoordinates M bounds d)).quasiMeasurePreserving.comp productQMP

/-- On the original whole-domain regular joint source and its untouched
complement, the weak Topological BODY support reads the original mixed
inverse-origin assembly as the actual physical cluster product on closed
time. Both reductions, their identical initial chart and their normalized
labels are produced on one AE set before any cluster witness is selected. -/
theorem ae_originalRegular_BODY_supported_trajectory
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      clusterSupportIndicator M (originalBoundary M deleted bounds) hd positive Lambda Gamma tau.1
        (originalAmbientInitial M bounds tau input) ≠ 0 →
      Set.EqOn (originalAssembly M tau input.1)
        (physicalClusterProductTrajectory M (originalBoundary M deleted bounds) hd positive Lambda Gamma
          (originalAmbientInitial M bounds tau input)) (Set.Icc 0 tau.1) := by
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  letI : SFinite joint := schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have regularAE : ∀ᵐ state ∂joint.restrict domain,
      ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    ae_restrict_of_ae (schedule.ae_definition73ScheduledRegularJointMeasure_contact
      M.molecule.wellFormed.linePathWellFormed presentations epsilon)
  have distinctAE : ∀ᵐ state ∂joint.restrict domain, Function.Injective state.2 := by
    rw [ae_restrict_iff' measurableDomain, ae_iff]
    simpa only [domain, Set.mem_ofPred_eq, Classical.not_imp] using
      schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
        M.molecule.wellFormed.linePathWellFormed presentations (by omega : 0 < d)
        positive M.molecule.data.layers tau
  have domainAE : ∀ᵐ state ∂joint.restrict domain, state ∈ domain := ae_restrict_mem measurableDomain
  have states : ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
      ∂((joint.restrict domain).prod volume),
      ((∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
        Function.Injective input.1.2) ∧ input.1 ∈ domain :=
    Measure.quasiMeasurePreserving_fst.ae ((regularAE.and distinctAE).and domainAE)
  have deletionPreserving : MeasurePreserving
      (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d) volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d)
      (finCongr deleted.deletion.lineCount_eq)
  have targetUnique :=
    RawIncidence.Definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_unique_of_same_labeling
      deleted.wellFormed.parentAcyclic.definition73AtomLinearization
      deleted.wellFormed.linePathWellFormed deleted.wellFormed.definition73AtomBranchPresentationFamily
      (by omega : 0 < d) positive tau
  have physicalUnique := (canonicalPhysicalInput_quasiMeasurePreserving M bounds d).ae
    (deletionPreserving.quasiMeasurePreserving.ae targetUnique)
  have productReduction := ae_canonicalClusterProduct_deletedReduction M deleted bounds
    M.molecule.labels.injective hd positive Lambda Gamma tau
  have physical := (originalAmbientInitial_quasiMeasurePreserving M bounds tau schedule presentations epsilon).ae
    (productReduction.and physicalUnique)
  filter_upwards [states, physical] with input qualifications physical
  intro active
  obtain ⟨⟨regular, distinct⟩, domainMember⟩ := qualifications
  have originalDomain : input.1.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau := domainMember
  have sourceLowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have targetLowest : 1 ≤ deleted.target.layers.bounds.ellLo := by
    rw [← deleted.deletion.bounds_eq, M.lowestLayer_eq]
    exact M.layer_positive
  let transported := deleted.deletion.definition73RealAssociatedStateTransport input.1
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let targetPresentations := deleted.wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := deleted.deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon input.1 regular targetPresentations
  have targetDomain := deleted.deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau input.1 originalDomain
  have targetDistinct := deleted.deletion.injective_definition73RealAssociatedStateTransport_times input.1 distinct
  let constructed : AssociatedTopologicalReduction deleted.target epsilon
      (targetAssembly M deleted tau input.1) tau.1 :=
    deleted.wellFormed.definition73AssembledGeneralAssociatedReduction hd targetLowest targetLabels
      targetPresentations tau positive transported targetRegular targetDomain targetDistinct
  have constructedLabels : constructed.lineParticleEquiv = targetLabels :=
    deleted.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd targetLowest targetLabels targetPresentations tau positive transported
      targetRegular targetDomain targetDistinct
  have sourceZero := M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_initialConfiguration
    hd sourceLowest Identity.equivFin presentations tau positive input.1 regular originalDomain distinct
  rw [M.lowestLayer_eq] at sourceZero
  have initialized : originalAssembly M tau input.1 0 = originalPhysicalInitial M tau input.1 := sourceZero
  have sourceRead := targetAssembly_readback M deleted tau epsilon presentations input.1 regular originalDomain
  have physicalInitial : canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input) =
      originalPhysicalInitial M tau input.1 := by
    have chart := congrArg Prod.fst ((canonicalProductCoordinates M bounds d).apply_symm_apply
      (originalPhysicalInitial M tau input.1, input.2))
    exact (canonicalProductCoordinates_fst M bounds _).symm.trans chart
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d
    (canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input))
  have constructedZero : targetAssembly M deleted tau input.1 0 = targetInitial := by
    funext particle
    obtain ⟨originalParticle, rfl⟩ := (finCongr deleted.deletion.lineCount_eq).surjective particle
    change targetAssembly M deleted tau input.1 0 (finCongr deleted.deletion.lineCount_eq originalParticle) =
      deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input))
        (finCongr deleted.deletion.lineCount_eq originalParticle)
    rw [AllODeletion.definition73PhysicalConfigurationMeasurableEquiv_apply]
    exact (congrFun (congrFun sourceRead 0) originalParticle).trans
      ((congrFun initialized originalParticle).trans (congrFun physicalInitial originalParticle).symm)
  have events := (clusterSupportIndicator_ne_zero_iff M (originalBoundary M deleted bounds)
    hd positive Lambda Gamma tau.1 (originalAmbientInitial M bounds tau input)).mp active
  let witnesses := fun cluster => Classical.choice (events cluster)
  obtain ⟨actualProductReduction, productParticles⟩ := physical.1 witnesses
  let product := physicalClusterProductTrajectory M (originalBoundary M deleted bounds)
    hd positive Lambda Gamma (originalAmbientInitial M bounds tau input)
  let targetProduct : RawTrajectory d deleted.target.incidence.lineCount :=
    fun query particle => product query ((finCongr deleted.deletion.lineCount_eq).symm particle)
  let castReduction : AssociatedTopologicalReduction deleted.target epsilon targetProduct tau.1 :=
    reduction_count_cast deleted.deletion.lineCount_eq actualProductReduction
  have castLabels : castReduction.lineParticleEquiv = targetLabels := by
    apply Equiv.ext
    intro line
    change (reduction_count_cast deleted.deletion.lineCount_eq actualProductReduction).lineParticle line = _
    rw [reduction_count_cast_particle, productParticles]
    rfl
  have productZero : product 0 = canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input) := by
    funext particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : M.molecule.data.incidence.Line ≃
      Fin M.molecule.data.incidence.lineCount).surjective particle
    exact (physicalClusterProductTrajectory_zero M (originalBoundary M deleted bounds) hd positive
      Lambda Gamma (originalAmbientInitial M bounds tau input) line).trans
        (canonicalPhysicalInput_line M bounds (originalAmbientInitial M bounds tau input) line).symm
  have targetProductZero : targetProduct 0 = targetInitial := by
    funext particle
    change product 0 ((finCongr deleted.deletion.lineCount_eq).symm particle) = _
    rw [productZero]
    rfl
  have sameLabels : constructed.lineParticleEquiv = castReduction.lineParticleEquiv :=
    constructedLabels.trans castLabels.symm
  have same := (physical.2 (targetAssembly M deleted tau input.1) targetProduct
    constructed castReduction constructedZero targetProductZero sameLabels).2
  have targetHorizon : associatedTransportTime deleted.target tau.1 = tau.1 :=
    (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).symm.trans
      (definition57ExactAssociatedTransportTime_eq M tau.1)
  intro query queryIn
  have targetQuery : query ∈ associatedReductionTimeWindow deleted.target tau.1 := by
    change query ∈ Set.Icc 0 (associatedTransportTime deleted.target tau.1)
    rwa [targetHorizon]
  funext particle
  have targetRead := congrFun (same targetQuery) (finCongr deleted.deletion.lineCount_eq particle)
  change targetAssembly M deleted tau input.1 query (finCongr deleted.deletion.lineCount_eq particle) =
    product query ((finCongr deleted.deletion.lineCount_eq).symm
      (finCongr deleted.deletion.lineCount_eq particle)) at targetRead
  rw [Equiv.symm_apply_apply] at targetRead
  exact (congrFun (congrFun sourceRead query) particle).symm.trans targetRead

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
