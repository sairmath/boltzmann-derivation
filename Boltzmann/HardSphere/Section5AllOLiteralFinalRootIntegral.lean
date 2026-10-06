module

public import Boltzmann.HardSphere.Section5AllOReplayFinalRootIntegral
public import Boltzmann.HardSphere.Section5AllOReplayIntegral

/-!
# The existing literal (7.8) regular functional in actual FINAL root coordinates

The original full regular lower integral is first identified with its own
mixed replay support and its UNCHANGED literal printed-minus bottom weight,
evaluated at forwardClock(invNormalized initial). If this original positive
functional is finite, positivity of its original epsilon prefactor derives
integrability of that support-restricted weight. No output-integrability
or independent flow-measurability premise is introduced.

The proved actual replay transport and final-root theorem then give genuine
almost-everywhere nonroot section integrability, an integrable final root
marginal, and the exact positive integral identity with the SAME existing
full regular functional. Its finiteness is an explicit premise, not a new
estimate. No new associated integral, density, measure or realization is
defined, and the printed-minus weight is not identified with (3.13).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal ENNReal

noncomputable section

/-- Finiteness of the EXISTING positive literal regular functional supplies
the needed source L1 hypothesis and gives its exact actual final-root
integral, retaining the original epsilon factor and all input clocks. -/
theorem section5AllOFullRegularLiteral_eq_finalRootLIntegral_of_finite
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hfull : source.IsFull) (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon) :
    let value := schedule.definition73FullRegularAssociatedLIntegral
      hfull deletion.source_wellFormed.linePathWellFormed presentations epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull hlowest labels tau fA initialLinks) input))
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let weight := fun initial : Configuration d source.incidence.lineCount =>
      definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks
        (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            deletion.source_wellFormed.lineEndWellFormed labels d).symm initial))
    let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
      (alexanderModifiedDynamicsRegularRealization hd hepsilon
        (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
        (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
        time (finCongr deletion.lineCount_eq particle)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
      (replay initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain source.layers tau}
    let transferred := fun final => ∑' initial :
      {initial // replay initial (associatedTransportTime source tau.1) = final},
        support.indicator weight initial.1
    let marginal := fun root : MoleculeRootConfiguration d source =>
      ∫ nonroot : MoleculeNonrootConfiguration d source,
        transferred (assembleMoleculeConfiguration labels (root, nonroot))
    value ≠ ∞ →
      (∀ᵐ root : MoleculeRootConfiguration d source,
        Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
          transferred (assembleMoleculeConfiguration labels (root, nonroot)))) ∧
      Integrable marginal ∧
      value = ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ∫⁻ root, ENNReal.ofReal (marginal root) := by
  dsimp only
  let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    deletion.source_wellFormed.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := source.incidence) origin
  let weight := fun initial : Configuration d source.incidence.lineCount =>
    definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks
      (clock (chart.symm initial))
  let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
    (alexanderModifiedDynamicsRegularRealization hd hepsilon
      (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory
      (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr deletion.lineCount_eq particle)
  let support := {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
    (replay initial) tau.1,
    reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain source.layers tau}
  intro finite
  have identity := deletion.section5AllOFullRegularAssociatedLIntegral_literalEquation78_replaySupport
    hd hfull hlowest labels presentations tau hepsilon schedule fA initialLinks
  have sourceFinite :
      (∫⁻ initial in support, ENNReal.ofReal (weight initial) ∂volume) < ∞ := by
    have factorPositive : 0 < definition73AssociatedEpsilonFactor d source.incidence epsilon :=
      zpow_pos hepsilon _
    apply ENNReal.lt_top_of_mul_ne_top_right (ha := (ENNReal.ofReal_pos.mpr factorPositive).ne')
    rw [← identity]
    exact finite
  have weightMeasurable : Measurable weight :=
    (measurable_definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks).comp
      (clock.measurable.comp chart.symm.measurable)
  have weightNonnegative (initial) : 0 ≤ weight initial :=
    definition73LiteralEquation78BottomWeight_nonneg
      hlowest labels tau fA initialLinks hepsilon _
  have sourceIntegrable : IntegrableOn weight support :=
    ⟨weightMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall weightNonnegative)).mpr sourceFinite⟩
  obtain ⟨_transferIntegrable, _transferMass, _absoluteIntegrable, _absoluteMass,
      sections, marginalIntegrable, marginalMass, _bound⟩ :=
    deletion.section5AllOReplay_supported_transfer_and_finalRoot_L1 hd hlowest labels
      presentations tau hepsilon (definition73RealAssociatedTimeDomain source.layers tau)
      (Subset.refl _) schedule (measurableSet_definition73RealAssociatedTimeDomain source.layers tau)
      weight sourceIntegrable
  refine ⟨sections, marginalIntegrable, ?_⟩
  rw [identity]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal marginalIntegrable]
  · rw [marginalMass]
    exact (ofReal_integral_eq_lintegral_ofReal sourceIntegrable
      (Filter.Eventually.of_forall weightNonnegative)).symm
  · apply Filter.Eventually.of_forall
    intro root
    apply integral_nonneg
    intro nonroot
    apply tsum_nonneg
    intro initial
    exact Set.indicator_nonneg (fun initial _ => weightNonnegative initial) _

end

end Boltzmann.Molecule.AllODeletion
