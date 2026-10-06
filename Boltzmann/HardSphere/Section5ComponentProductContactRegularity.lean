module

public import Boltzmann.HardSphere.Section5ExactComponentAssembledHistory
public import Boltzmann.HardSphere.Section5ActualAETopologicalGeometricHistory
public import Boltzmann.HardSphere.AlexanderGlobalConstruction

/-!
# Actual component products have unique nongrazing geometric contacts

The proved ambient assembly has the original C-incidence and bottom state.
Its existing causal replay identification puts that entire closed history
on an actual Alexander trajectory. Contact uniqueness and nongrazing then
follow from the existing construction and trajectory uniqueness. This
avoids a new simultaneous-overlap exceptional-set argument. Only component
BODY events are required; cross-component collisions need not be absent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem ae_C_history_contactRegular
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (reduction : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → reduction.lineParticleEquiv = Identity.equivFin →
        ∀ query ≤ associatedTransportTime data tau.1,
          HasNoGrazingContact epsilon (gamma query) ∧
            HasUniqueContactPair epsilon (gamma query) := by
  let deletion := AllODeletion.done data wf onlyC
  let labels := deletion.transportNormalizedLineLabeling Identity.equivFin
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning labels : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deletion hd positive tau lowest Identity.equivFin
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization]
    with initial replay
  intro gamma reduction initialized named query bounded
  obtain ⟨outside, _actual, _actualNamed, _domain, same⟩ :=
    replay gamma reduction initialized named
  let input := deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  obtain ⟨certificate, nongrazing, unique, _bound⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd positive (section5CausalReplayGoverning labels) input outside
  have selected : realization.trajectory input = certificate.trajectory :=
    (realization.extendTrajectory_eq_certificate _ outside).trans
      (realization.trajectory_unique input outside certificate).symm
  have equal : certificate.trajectory query = gamma query := by
    funext particle
    have read := same query bounded particle
    change realization.trajectory input query particle = gamma query particle at read
    rw [selected] at read
    exact read
  rw [← equal]
  exact ⟨nongrazing query, unique query⟩

/-- On ONE original physical input conull set, the full original ambient
history assembled from arbitrary component BODY witnesses has unique,
nongrazing geometric contact pairs through the CLOSED layer. Original
component paths, physical labels and absolute atom clocks are preserved.
The proof requires no global no-cross or chronological-contact premise. -/
theorem ae_componentWitnesses_contactRegularAmbientHistory_with_coordinates
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
      (family.component index).data {family.componentEquiv index})
    (labels : ∀ index line, (family.component index).particleLabel line =
      ambient.1.particleLabel ((restrictions index).lineEquiv.symm line).1) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (index : Definition55ComponentLabel k) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1 (family.component index) initial,
        ∃ (gamma : RawTrajectory d ambient.1.data.incidence.lineCount)
          (reduction : AssociatedTopologicalReduction ambient.1.data epsilon gamma tau.1),
          AdmissibleTrajectory epsilon gamma ∧ reduction.lineParticleEquiv = Identity.equivFin ∧
          reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.1.data.layers tau ∧
          (∀ query ≤ tau.1, HasNoGrazingContact epsilon (gamma query) ∧
            HasUniqueContactPair epsilon (gamma query)) ∧
          (∀ index, (restrictions index).pullbackAllEdgeRealAssociatedState
            (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) =
              ((witnesses index).reduction.absoluteClockEdgePhase,
                (witnesses index).reduction.absoluteClockAtomTimes)) ∧
          ∀ index, ∀ query ≤ tau.1, ∀ line : (family.component index).data.incidence.Line,
            gamma query (Identity.equivFin ((restrictions index).lineEquiv.symm line).1) =
              moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial
                query (Identity.equivFin line) := by
  have lowest : 1 ≤ ambient.1.data.layers.bounds.ellLo := by
    rw [ambient.1.lowestLayer_eq]
    exact ambient.1.layer_positive
  have regular := ae_C_history_contactRegular ambient.1.wellFormed ambient.1.isCMolecule
    hd positive tau lowest
  filter_upwards [ae_componentWitnesses_assembledAmbientHistory_with_coordinates hd positive Lambda Gamma tau family restrictions,
    ae_moleculePartialTrajectory_initial_of_ae hd positive Lambda Gamma ambient.1 regular]
    with initial assembled generic
  intro witnesses
  obtain ⟨gamma, reduction, admissible, named, domain, coordinates, reads⟩ := assembled witnesses
  have initialized : gamma 0 = moleculePartialTrajectory hd positive Lambda Gamma ambient.1 initial 0 := by
    funext particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : ambient.1.data.incidence.Line ≃ _).surjective particle
    have covered : ambient.1.particleLabel line ∈
        Finset.univ.biUnion (fun index => (family.component index).particleSet) := by
      rw [family.particleSets_cover]
      exact Finset.mem_univ _
    obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
    let localLine := (family.component index).lineLabelEquiv.symm ⟨ambient.1.particleLabel line, member⟩
    have localLabel : (family.component index).particleLabel localLine = ambient.1.particleLabel line :=
      congrArg Subtype.val ((family.component index).lineLabelEquiv.apply_symm_apply _)
    have originalLine : ((restrictions index).lineEquiv.symm localLine).1 = line :=
      ambient.1.lineLabelEquiv.injective (Subtype.ext ((labels index localLine).symm.trans localLabel))
    have sourceRead := reads index 0 (zero_le : (0 : ℝ≥0) ≤ tau.1) localLine
    rw [originalLine, moleculePartialTrajectory_zero_line, localLabel] at sourceRead
    rw [moleculePartialTrajectory_zero_line]
    exact sourceRead
  refine ⟨gamma, reduction, admissible, named, domain, ?_, coordinates, reads⟩
  intro query bounded
  exact generic gamma reduction initialized named query
    ((ambient.1.associatedTransportTime_eq tau.1).symm ▸ bounded)

/-- The established closed component history interface. -/
theorem ae_componentWitnesses_contactRegularAmbientHistory
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient) :
    let restrictions := fun index => Classical.choose (family.realizesComponent index)
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (index : Definition55ComponentLabel k) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1 (family.component index) initial,
        ∃ (gamma : RawTrajectory d ambient.1.data.incidence.lineCount)
          (reduction : AssociatedTopologicalReduction ambient.1.data epsilon gamma tau.1),
          AdmissibleTrajectory epsilon gamma ∧ reduction.lineParticleEquiv = Identity.equivFin ∧
          reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.1.data.layers tau ∧
          (∀ query ≤ tau.1, HasNoGrazingContact epsilon (gamma query) ∧
            HasUniqueContactPair epsilon (gamma query)) ∧
          ∀ index, ∀ query ≤ tau.1, ∀ line : (family.component index).data.incidence.Line,
            gamma query (Identity.equivFin ((restrictions index).lineEquiv.symm line).1) =
              moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial
                query (Identity.equivFin line) := by
  let restrictions := fun index => Classical.choose (family.realizesComponent index)
  have labels (index : Definition55ComponentLabel k) (line : (family.component index).data.incidence.Line) :
      (family.component index).particleLabel line = ambient.1.particleLabel
        ((restrictions index).lineEquiv.symm line).1 := by
    have named := (Classical.choose_spec (family.realizesComponent index))
      ((restrictions index).lineEquiv.symm line)
    change (family.component index).particleLabel
      ((restrictions index).lineEquiv ((restrictions index).lineEquiv.symm line)) = _ at named
    rwa [Equiv.apply_symm_apply] at named
  filter_upwards [ae_componentWitnesses_contactRegularAmbientHistory_with_coordinates
    hd positive Lambda Gamma tau family restrictions labels] with initial assembled
  intro witnesses
  obtain ⟨gamma, reduction, admissible, named, domain, regular, _coordinates, reads⟩ := assembled witnesses
  exact ⟨gamma, reduction, admissible, named, domain, regular, reads⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
