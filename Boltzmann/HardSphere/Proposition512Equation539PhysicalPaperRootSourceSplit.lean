module

public import Boltzmann.HardSphere.Proposition512Equation533Parameters
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst

/-!
# Paper-root physical source split before equation (5.39)

The equation-(5.36) physical source is split into its regular and actual
equation-(5.17) branches without returning to the older broad normalized-tail
boundary.  The support-aware regular class-first boundary already proves
integrability and summability of the complete regular source.  Integrability
of the total source follows from the equation-(5.35) full-flow slice, so
integrability and outer summability of the unchanged actual source branch are
derived by subtraction.

The final theorem rewrites the current truncated correlation as the unique
root epsilon factor times the honest zero-extended regular class-first series
plus the unchanged actual ambient source series.  No coverage, full-flow
construction, equation-(5.6) bridge, orbit equality, or post-`L1` conclusion
is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## The unchanged actual ambient source -/

/-- The `n`-th actual equation-(5.17) source contribution after integration
over the complete ambient tail, with exactly the grand-canonical coefficient
`1 / n!`. -/
noncomputable def definition539PhysicalPaperRootActualAmbientSourceSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    ∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail ∂volume

/-! ## Private regular and total-source algebra -/

/-- The matching regular ambient source summand.  Its public stable endpoint
is the class-first theorem on the supplied regular boundary. -/
private noncomputable def
    definition539PhysicalPaperRootRegularAmbientSourceSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    ∫ tail,
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail ∂volume

/-- The total equation-(5.17) source slice is integrable because it is
pointwise the already-integrable equation-(5.35) full-flow slice. -/
private theorem definition539PhysicalPaperRoot_sourceSplitTail_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    Integrable (definition537PhysicalEquation517SourceSplitTailValue
      data i family sources z n) volume := by
  have fullFlowIntegrable :=
    definition536_currentLayerFullFlowTailIntegrable data realBoundary i s n
      (family.truncated (s + n)) (family.compatibility (s + n)) z
  apply fullFlowIntegrable.congr
  filter_upwards with tail
  exact
    definition537_previousSignedFullFlow_eq_physicalEquation517SourceSplitTailValue
      data i family sources z n tail

/-! ## Derived actual-source integrability and summability -/

/-- Every complete actual-error ambient source tail is integrable.  This is
derived as the difference between the complete source split and the
support-aware regular source; it is not an additional analytic premise. -/
theorem definition539PhysicalPaperRootActualSourceTail_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (regularBoundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Integrable (definition537PhysicalActualErrorEquation517SourceTailValue
      data i family sources z n) volume := by
  have differenceIntegrable :=
    (definition539PhysicalPaperRoot_sourceSplitTail_integrable data
      realBoundary i family sources z n).sub
      (regularBoundary.integration n).broadSourceTailValue_integrable
  apply differenceIntegrable.congr
  filter_upwards with tail
  unfold definition537PhysicalEquation517SourceSplitTailValue
  change
    (definition537PhysicalRegularEquation517SourceTailValue
          data i family sources z n tail +
        definition537PhysicalActualErrorEquation517SourceTailValue
          data i family sources z n tail) -
        definition537PhysicalRegularEquation517SourceTailValue
          data i family sources z n tail =
      definition537PhysicalActualErrorEquation517SourceTailValue
        data i family sources z n tail
  ring

/-- One complete source summand is the sum of its regular and actual ambient
source summands. -/
private theorem definition539PhysicalPaperRoot_sourceSummand_eq_add
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (regularBoundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n =
      definition539PhysicalPaperRootRegularAmbientSourceSummand
          data i family sources z n +
        definition539PhysicalPaperRootActualAmbientSourceSummand
          data i family sources z n := by
  unfold definition537PhysicalEquation517SourceCorrelationSummand
    definition537PhysicalEquation517SourceSplitTailValue
    definition539PhysicalPaperRootRegularAmbientSourceSummand
    definition539PhysicalPaperRootActualAmbientSourceSummand
  rw [integral_add
    (regularBoundary.integration n).broadSourceTailValue_integrable
    (definition539PhysicalPaperRootActualSourceTail_integrable data
      realBoundary i family sources z n regularBoundary)]
  ring

/-- The complete actual ambient source series is genuinely summable.  The
proof subtracts the support-aware regular series from the already-summable
complete equation-(5.36) source series. -/
theorem definition539PhysicalPaperRootActualAmbientSource_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (regularBoundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Summable (definition539PhysicalPaperRootActualAmbientSourceSummand
      data i family sources z) := by
  have totalSummable :=
    definition537PhysicalEquation517SourceCorrelationSummand_summable
      data realBoundary i family sources z
  have regularSummable : Summable
      (definition539PhysicalPaperRootRegularAmbientSourceSummand
        data i family sources z) := by
    change Summable fun n : ℕ ↦
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailValue
            data i family sources z n tail ∂volume
    exact regularBoundary.fixedSourceSeries_summable
  apply (totalSummable.sub regularSummable).congr
  intro n
  rw [definition539PhysicalPaperRoot_sourceSummand_eq_add data realBoundary i
    family sources z n regularBoundary]
  ring

/-! ## The source-facing equation-(5.38) endpoint -/

/-- The current truncated correlation is the root epsilon factor times the
support-aware regular class-first series plus the unchanged actual ambient
source series.  This is the strongest source split currently derivable
without a regular or actual source-to-post-`L1` orbit bridge. -/
theorem definition539PhysicalPaperRootTarget_eq_regularClassFirst_add_actualAmbient
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (regularBoundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z)) :
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ((∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
              data i family sources (paperConfigurationToConfiguration z)
              regularBoundary.penroseBlock regularBoundary.factorization
              regularBoundary.localOrbit definition511Class k) +
          ∑' n : ℕ,
            definition539PhysicalPaperRootActualAmbientSourceSummand
              data i family sources (paperConfigurationToConfiguration z) n) := by
  unfold definition533TargetTruncatedCorrelation
  rw [definition537_currentLayerCorrelation_eq_physicalEquation517SourceSeries
    data decomposition analytic compatibility realBoundary i family sources
      (paperConfigurationToConfiguration z)]
  congr 1
  calc
    (∑' n : ℕ,
        definition537PhysicalEquation517SourceCorrelationSummand data i family
          sources (paperConfigurationToConfiguration z) n) =
        ∑' n : ℕ,
          (definition539PhysicalPaperRootRegularAmbientSourceSummand data i
              family sources (paperConfigurationToConfiguration z) n +
            definition539PhysicalPaperRootActualAmbientSourceSummand data i
              family sources (paperConfigurationToConfiguration z) n) := by
      apply tsum_congr
      intro n
      exact definition539PhysicalPaperRoot_sourceSummand_eq_add data
        realBoundary i family sources (paperConfigurationToConfiguration z) n
          regularBoundary
    _ =
        (∑' n : ℕ,
          definition539PhysicalPaperRootRegularAmbientSourceSummand data i
            family sources (paperConfigurationToConfiguration z) n) +
          ∑' n : ℕ,
            definition539PhysicalPaperRootActualAmbientSourceSummand data i
              family sources (paperConfigurationToConfiguration z) n :=
      regularBoundary.fixedSourceSeries_summable.tsum_add
        (definition539PhysicalPaperRootActualAmbientSource_summable data
          realBoundary i family sources (paperConfigurationToConfiguration z)
            regularBoundary)
    _ = _ := by
      unfold definition539PhysicalPaperRootRegularAmbientSourceSummand
      rw [regularBoundary.eq_classFirstShiftedOrbit]

end

end Boltzmann.HardSphere
