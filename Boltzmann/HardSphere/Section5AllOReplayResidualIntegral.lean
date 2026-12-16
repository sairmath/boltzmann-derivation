module

public import Boltzmann.HardSphere.Section5AllOReplayResidualMass
public import Boltzmann.HardSphere.Section5AllOReplayIntegral

/-!
# Literal equation-(7.8) weight on the original ordered residual source

The existing full mixed regular associated integral equals the actual
ordinary residual-profile expression, with the profile limit taken at each
compact inner cutoff before removing that cutoff. The bottom weight is the
UNCHANGED literal equation-(7.8) weight, including its minus shifts, absolute
densities and initial-link factor. The original epsilon prefactor and the
forward clock of inverse normalized physical initial data are explicit.

No continuity, compact support or finite integral is imposed on the original
density weight. The extension is justified by the previously proved AE
identity of the completed ordered residual limit with the actual selected
replay indicator; lower integrals preserve that AE identity after multiplying
by the original nonnegative weight. In particular the weight is not moved
inside an unproved profile-limit or bottom-integral interchange.

No measure or associated integral is redefined. This is an exact ordered
distributional representation of the existing literal full regular integral,
not sharp-D single-scale convergence, every-fixed-root AE, or an identification
of the printed minus convention with the separate plus convention of (3.13).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical Boltzmann.HardSphere MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- The original literal full associated weight may be integrated against
the completed actual residual-profile limit. The original nonnegative
weight can have infinite integral; no density approximation is assumed. -/
theorem section5AllOFullRegularAssociatedLIntegral_literalEquation78_eq_orderedResidualProfile
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hfull : source.IsFull) (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
    (profile : (source.incidence.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (nonnegative : ∀ residual, 0 ≤ profile residual)
    (compactProfile : HasCompactSupport profile)
    (unitMass : ∫ residual, profile residual ∂(Measure.pi fun _ : source.incidence.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) :
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let toBottom := fun initial : Configuration d source.incidence.lineCount =>
      definition73BottomClockOriginMeasurableEquiv origin
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.source_wellFormed.lineEndWellFormed labels d).symm initial)
    schedule.definition73FullRegularAssociatedLIntegral
        hfull deletion.source_wellFormed.linePathWellFormed presentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull hlowest labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ∫⁻ initial : Configuration d source.incidence.lineCount,
          ENNReal.ofReal (definition73LiteralEquation78BottomWeight
            hlowest labels tau fA initialLinks (toBottom initial)) *
          ENNReal.ofReal (Filter.limUnder atTop (fun n : ℕ =>
            Filter.limUnder atTop (fun scale : ℝ =>
              ∫ outputs,
                (scale ^ Module.finrank ℝ
                    (source.incidence.Atom → Definition73LocalPhaseTimeOutput d) *
                  profile (scale • definition73FixedBottomLiteralPrintedResidual
                    deletion.source_wellFormed.linePathWellFormed presentations epsilon
                    (toBottom initial) outputs)) *
                  (definition73FixedBottomPrintedFluxProduct
                    deletion.source_wellFormed.linePathWellFormed presentations epsilon
                    (toBottom initial) outputs).toReal *
                  (max 0 (min 1 ((n : ℝ) + 1 - ‖outputs‖)) *
                    definition73WholeRealDomainCutoff source.layers tau n
                      (fun atom => (outputs atom).2))
                ∂(Measure.pi fun _ : source.incidence.Atom =>
                  (volume : Measure (Definition73LocalPhaseTimeOutput d)))))) ∂volume := by
  dsimp only
  rw [deletion.section5AllOFullRegularAssociatedLIntegral_literalEquation78_replaySupport
    hd hfull hlowest labels presentations tau hepsilon schedule fA initialLinks]
  congr 1
  let event : Set (Configuration d source.incidence.lineCount) :=
    {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
        (fun time particle =>
          (alexanderModifiedDynamicsRegularRealization hd hepsilon
            (section5CausalReplayGoverning
              (deletion.transportNormalizedLineLabeling labels))).trajectory
              (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
              time (finCongr deletion.lineCount_eq particle)) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain source.layers tau}
  have eventEq : definition73PhysicalLabeledReductionTimeSet source epsilon tau labels
      (definition73RealAssociatedTimeDomain source.layers tau) =ᵐ[volume] event := by
    filter_upwards [deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd hlowest labels presentations tau hepsilon schedule] with initial same
    exact propext (same _)
  have measurableEvent : NullMeasurableSet event volume :=
    (deletion.source_wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
      hd hlowest labels presentations tau hepsilon
      (definition73RealAssociatedTimeDomain source.layers tau) (Subset.refl _)
      schedule (measurableSet_definition73RealAssociatedTimeDomain source.layers tau)).congr eventEq
  rw [← lintegral_indicator₀ measurableEvent]
  apply lintegral_congr_ae
  filter_upwards [deletion.section5AllO_ae_tendsto_residualProfile_openDomain_replay_indicator
    hd hlowest labels presentations tau hepsilon schedule] with initial converges
  dsimp only at converges
  rw [(converges profile nonnegative compactProfile unitMass).limUnder_eq]
  change event.indicator _ initial =
    _ * ENNReal.ofReal (if initial ∈ event then (1 : ℝ) else 0)
  by_cases member : initial ∈ event
  · rw [Set.indicator_of_mem member, ite_eq_left member]
    simp only [ENNReal.ofReal_one, mul_one]
  · rw [Set.indicator_of_notMem member, ite_eq_right member]
    simp only [ENNReal.ofReal_zero, mul_zero]

end

end Boltzmann.Molecule.AllODeletion
