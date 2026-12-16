module

public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.Molecule.ActualReductionSupportTransferIntegral
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Actual all-O replay transport and its FINAL root marginal

The support is the ORIGINAL mixed molecule's own labeled reduction on the
actual selected C-target replay pulled back to every original particle.
Its null measurability follows from the proved actual support equivalence.
Genuine original reductions discharge the final-transport theorem, including
its internally constructed measurable word partition and null-image bound.

The resulting literal raw-fiber density is a function of the FINAL full
configuration. Only then is the original root/nonroot chart applied. Its
nonroot sections are integrable at almost every final root, and the final
root marginal is L1-bounded by the original support-restricted input norm.
The signed integral and absolute-density integral are separately retained.
No initial-root split is substituted, and no every-fixed-root claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual mixed replay raw operator has genuine L1 transport and an
integrable FINAL root marginal. The density need only be integrable on
this own original mixed support, whose measurability is proved internally. -/
theorem section5AllOReplay_supported_transfer_and_finalRoot_L1
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes source.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain source.layers tau)
    (schedule : source.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
      (alexanderModifiedDynamicsRegularRealization hd hepsilon
        (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
        time (finCongr deletion.lineCount_eq particle)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
      (replay initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
    ∀ f : Configuration d source.incidence.lineCount → ℝ, IntegrableOn f support →
      let transferred := fun final => ∑' initial :
        {initial // replay initial (associatedTransportTime source tau.1) = final},
          support.indicator f initial.1
      let absoluteTransferred := fun final => ∑' initial :
        {initial // replay initial (associatedTransportTime source tau.1) = final},
          |support.indicator f initial.1|
      let rootMarginal := fun root : MoleculeRootConfiguration d source =>
        ∫ nonroot : MoleculeNonrootConfiguration d source,
          transferred (assembleMoleculeConfiguration labels (root, nonroot))
      Integrable transferred ∧ (∫ final, transferred final) = ∫ initial in support, f initial ∧
        Integrable absoluteTransferred ∧
        (∫ final, absoluteTransferred final) = ∫ initial in support, |f initial| ∧
        (∀ᵐ root : MoleculeRootConfiguration d source,
          Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
            transferred (assembleMoleculeConfiguration labels (root, nonroot)))) ∧
        Integrable rootMarginal ∧
        (∫ root, rootMarginal root) = ∫ initial in support, f initial ∧
        (∫ root, |rootMarginal root|) ≤ ∫ initial in support, |f initial| := by
  let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
    (alexanderModifiedDynamicsRegularRealization hd hepsilon
      (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
      (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr deletion.lineCount_eq particle)
  let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
    (replay initial) tau.1,
    reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
  change ∀ f, IntegrableOn f support → _
  intro f hf
  have initialized (initial) : replay initial 0 = initial := by
    funext particle
    dsimp only [replay]
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle
  have supportEq : definition73PhysicalLabeledReductionTimeSet source epsilon tau labels timeSet
      =ᵐ[volume] support := by
    filter_upwards [deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd hlowest labels presentations tau hepsilon schedule] with initial same
    exact propext (same timeSet)
  have supportMeasurable : NullMeasurableSet support volume :=
    (deletion.source_wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas).congr supportEq
  have laws := actualReductionSupport_rawFiber_transfer_integrable_and_integral
    schedule deletion.source_wellFormed.linePathWellFormed presentations labels
    (lt_of_lt_of_le (by decide : 0 < 2) hd) hepsilon tau replay initialized support
    supportMeasurable (fun _ member => ⟨member.choose, member.choose_spec.1⟩) f hf
  let transferred := fun final => ∑' initial :
    {initial // replay initial (associatedTransportTime source tau.1) = final},
      support.indicator f initial.1
  let absoluteTransferred := fun final => ∑' initial :
    {initial // replay initial (associatedTransportTime source tau.1) = final},
      |support.indicator f initial.1|
  have transferredIntegrable : Integrable transferred := laws.2.1
  have absoluteIntegrable : Integrable absoluteTransferred := laws.2.2.2.1
  have outputBound : (∫ final, |transferred final|) ≤ ∫ initial in support, |f initial| := by
    rw [← laws.2.2.2.2]
    apply integral_mono_ae transferredIntegrable.abs absoluteIntegrable
    filter_upwards [laws.1] with final summable
    have normSummable : Summable (fun initial :
        {initial // replay initial (associatedTransportTime source tau.1) = final} =>
          ‖support.indicator f initial.1‖) := by
      simpa only [Real.norm_eq_abs] using summable
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm normSummable
  letI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d source)) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d source)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d source labels
  have preserves : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d source)).prod
        (volume : Measure (MoleculeNonrootConfiguration d source))) volume :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d source labels).symm
  have assembledIntegrable : Integrable
      (fun parts : MoleculeRootConfiguration d source × MoleculeNonrootConfiguration d source =>
        transferred (assembleMoleculeConfiguration labels parts))
      ((volume : Measure (MoleculeRootConfiguration d source)).prod volume) := by
    have composed := (preserves.integrable_comp_emb chart.symm.measurableEmbedding).mpr
      transferredIntegrable
    simpa only [Function.comp_def, chart,
      moleculeConfigurationSplitMeasurableEquiv_symm_apply] using composed
  have marginalIntegral :
      (∫ root : MoleculeRootConfiguration d source,
        ∫ nonroot : MoleculeNonrootConfiguration d source,
          transferred (assembleMoleculeConfiguration labels (root, nonroot))) =
        ∫ initial in support, f initial := by
    rw [← integral_prod _ assembledIntegrable]
    have chartIntegral := preserves.integral_comp chart.symm.measurableEmbedding transferred
    have same :
        (∫ parts : MoleculeRootConfiguration d source × MoleculeNonrootConfiguration d source,
          transferred (assembleMoleculeConfiguration labels parts)
          ∂((volume : Measure (MoleculeRootConfiguration d source)).prod volume)) =
          ∫ final, transferred final := by
      simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using chartIntegral
    exact same.trans laws.2.2.1
  refine ⟨laws.2.1, laws.2.2.1, laws.2.2.2.1, laws.2.2.2.2,
    Boltzmann.Molecule.Integrable.ae_integrable_nonroot_of_assemble d source labels transferredIntegrable,
    assembledIntegrable.integral_prod_left, marginalIntegral, le_trans ?_ outputBound⟩
  calc
    _ ≤ ∫ root : MoleculeRootConfiguration d source,
        ∫ nonroot : MoleculeNonrootConfiguration d source,
          |transferred (assembleMoleculeConfiguration labels (root, nonroot))| := by
      apply integral_mono_ae assembledIntegrable.integral_prod_left.abs
        assembledIntegrable.abs.integral_prod_left
      exact Filter.Eventually.of_forall (fun root => by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun nonroot : MoleculeNonrootConfiguration d source =>
            transferred (assembleMoleculeConfiguration labels (root, nonroot))))
    _ = ∫ final, |transferred final| := by
      rw [← integral_prod _ assembledIntegrable.abs]
      have chartIntegral := preserves.integral_comp chart.symm.measurableEmbedding
        (fun final => |transferred final|)
      simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using chartIntegral

end

end Boltzmann.Molecule.AllODeletion
