module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusVelocityTail
public import Boltzmann.Main.Section92ActualCoveredPlusVelocityPropagation

/-!
# The covered PLUS velocity tail with the actual source-side propagation

NATIVE's `covered_plus_velocity_propagation` (main `e9322533c`) discharges
the explicit propagation hypothesis of HUB's
`actual_covered_plus_velocity_tail_le_weighted` with the concrete ratio
`coveredPlusVelocityPropagationRatio source = 1 / sqrt(lineCount)`. This
module is the connection: the same tail bound with no free `c` and no
propagation premise. The only side condition is `1 ≤ lineCount`, which the
downstream covered-rate assembly discharges from the actual source's
original atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredPlusVelocityTailConnected

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- **High-velocity tail, connected.** The covered PLUS payload integrated
over the high-velocity tail set is at most the Gaussian tail factor at the
actual propagation ratio times the weighted source integral. No free ratio
and no propagation premise: both are NATIVE's published source-side
readback. -/
theorem actual_covered_plus_velocity_tail_le_weighted_actual
    (input : QualifiedSourceInput source family d p.epsilon)
    (linePositive : 1 ≤ source.molecule.data.incidence.lineCount)
    (tau_same : input.tau = p.tau) (beta : ℝ) (betaPositive : 0 < beta) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    (∫⁻ raw, (Section92ActualCoveredOriginalPlusVelocityTail.velocityTailSet
        (source := source) (d := d) Cv p.epsilon).indicator
        (Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite input) raw
      ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon) ≤
      ENNReal.ofReal (Real.exp (-(beta / 5) *
          (Section92ActualCoveredPlusVelocityPropagation.coveredPlusVelocityPropagationRatio
            source * |Real.log p.epsilon| ^ Cv) ^ 2)) *
        ∫⁻ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
          ENNReal.ofReal (source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
            Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon :=
  Section92ActualCoveredOriginalPlusVelocityTail.actual_covered_plus_velocity_tail_le_weighted
    p hd two f0 finite input tau_same beta betaPositive
    (Section92ActualCoveredPlusVelocityPropagation.coveredPlusVelocityPropagationRatio source) Cv
    (Section92ActualCoveredPlusVelocityPropagation.coveredPlusVelocityPropagationRatio_pos
      source linePositive)
    q ell before highest T horizon Bq BqNonnegative solutionBound schedule
    (fun raw nonzero high =>
      Section92ActualCoveredPlusVelocityPropagation.covered_plus_velocity_propagation
        p hd two f0 finite input Cv raw nonzero high)

end
end Boltzmann.Estimates.Section92ActualCoveredPlusVelocityTailConnected
