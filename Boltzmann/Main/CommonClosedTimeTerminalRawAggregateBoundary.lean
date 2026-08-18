import Boltzmann.Basic.Definition16Sequences
import Boltzmann.Estimates.PositiveTimeCommonContextFamily
import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
import Boltzmann.Estimates.TwoParticle
import Boltzmann.Kinetic.PaperSolution
import Boltzmann.Main.CommonClosedTimeTerminalAggregateBoundary
import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
import Boltzmann.Main.Proposition518Equation579AggregateInitialSeriesBoundary
import Boltzmann.Main.Proposition518RepresentationNeutralRawAggregateBoundary
import Boltzmann.Molecule.CumulantFormula
import Boltzmann.Statistical.CorrelationError

/-!
# Common closed time from a terminal raw aggregate and initial density cap

## Source map

Definition 1.3 and equations (1.7)--(1.8) and (1.11), printed on page 5,
supply the inherited initial law and hard-sphere correlation.  Definition 1.4
and equations (1.13), (1.16), and (1.18), printed on page 6, supply the
inherited Boltzmann solution and Maxwellian setting and the correlation-error
target.  The finite spatial-density cap below is stated directly on `f0`;
this theorem does not infer it from the positive terminal Maxwellian input.
Definition 1.6 and equation (1.30), printed on page 13, provide the inherited
time convention.  Equations (1.32) and (1.34), printed on page 14, fix the
hierarchy scales with `A_L = |log epsilon|` and the paper exponent.
Proposition 3.25 and equations (3.14)--(3.19), printed on pages 33--34,
provide the inherited positive-time branch.  The new aggregate constructor
uses equation (3.15) and only the initial-value clause of equation (3.16),
and the terminal neutral view supplies the zero-layer clause of equation
(3.18).  The still-explicit `Proposition325LayerZeroTruncationMatch` is the
independent almost-everywhere seam between the exact and truncated
correlations; equation (3.17) is not consumed by the new zero branch.
Proposition 5.16, printed on page 49, supplies the inherited empty-subset
normalization.
Equations (5.70) and (5.74)--(5.80), printed on pages 54--55, motivate the
supplied whole raw aggregate representation.  The corrected selected-forest
route toward equations (5.81)--(5.82), printed on page 56, supplies the
imported aggregate gap rate, while Step 5 on printed page 62 supplies the
excluded-overlap rate.  The existing terminal aggregate theorem then combines
the constructed zero boundary with the positive-time common family, whose
Propositions 6.1--6.3 and equations (6.1)--(6.5), printed on page 61, feed
the inherited Steps 1--5 on printed page 62.

The initial spatial-density cap is explicit.  It is not replaced by the
positive terminal Maxwellian estimate, which controls the solution at the
selected positive time rather than the initial density.

## Nonclaims

The theorem constructs neither the supplied raw aggregate representation nor
the layer-zero truncation match.  It never projects an aggregate equality to
an individual cumulant, constructs a legacy enumeration payload, or reverses
a representation.  It does not prove printed equation (5.81), complete
equation (5.82), Proposition 5.18, the missing B0 estimate, the common family,
its analytic inputs, or Theorem 1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- One common closed-time threshold when the terminal zero branch is supplied
by a truncation match, a whole raw aggregate representation, and an explicit
finite initial spatial-density cap. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound
    (d L : ℕ) (T : ℝ≥0) (rho : ℝ≥0∞)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition518Equation579RawAggregateCumulantRepresentation
              (family.context ⟨T, hT, le_rfl⟩).data →
          AESpatialDensityBound
              (fun w ↦ f0 w) rho →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilonClosed, hepsilonClosed, hclosed⟩ :=
    Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  obtain ⟨epsilonAggregate, hepsilonAggregate, haggregate⟩ :=
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_commonContext_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  let epsilon0 : ℝ := min epsilonClosed epsilonAggregate
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonClosed hepsilonAggregate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilonBound family inputs
    htruncation hraw hrho s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  have haggregateAtTerminal :
      Proposition325LayerZeroCumulantExpansionBound ctx.data :=
    haggregate ctx (family.layerCount_eq terminal)
      (by
        rw [family.epsilon_eq terminal]
        exact le_trans hepsilonBound (min_le_right _ _))
      (inputs.mainEstimates terminal)
      (by simpa [ctx, terminal] using hraw)
      (by
        have hdensity_eq :
            (family.context terminal).data.initialOneParticleDensity = f0 :=
          ((family.matchesInitialLaw terminal).1).trans
            (family.initialDensity_eq terminal)
        simpa [ctx, hdensity_eq] using hrho)
  exact hclosed f0 f originalFlow solution epsilon hepsilon
    (le_trans hepsilonBound (min_le_left _ _)) family inputs
    (by simpa [ctx, terminal] using htruncation)
    (by simpa [ctx, terminal] using haggregateAtTerminal)
    s hs1 hslog t ht

end

end Boltzmann.Main

#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound
