module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsumMajorant
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly

/-!
# Cross-tail `L1` constructor for the Tonelli paper-root assembly

The Tonelli paper-root assembly carries `nonroot_integral_tsum` as a
hypothesis: for every exact molecule, physical support, and paper root, an
`L1` series statement across the tail count, whose second half is genuine
summability of the integrated norms.  This file derives that field instead
of assuming it.

The derivation is not circular.  The published cross-tail engine reaches
the same nonnegative dominated-convergence argument only through a complete
`Definition538Equation517ActualErrorPostL1Boundary`, which already contains
the field being constructed.  Inspecting that proof shows it reads exactly
three facts from the boundary, so the three are taken here as explicit
hypotheses.  Two of them are already assembly fields, and the third, the
physical-majorant `HasSum`, is supplied by the assembly's own retained-lift
bridge together with the equation-(5.35) previous factorial series.  The
fixed-tail domination is restated from the single sector tail integrability
it actually uses.

The honest accounting is a trade, not an elimination.  What disappears is
an analytic premise: summability of a series of integrated norms, now
proved by dominated convergence against the equation-(5.32) upper output.

What the constructor demands in exchange is, in full: two per-tail-count
single-variable `AEStronglyMeasurable` families, one for the majorant term
and one for the signed actual term; the equation-(5.32) upper integrable
family; and the ambient `compatibility` and equation-(5.35) real
correlation boundaries, which are not fields of the assembly.  The latter
three already appear as inputs of the assembly's own downstream endpoints,
so they are not new to the chain, but they are new to this constructor.

No entailment either way is claimed between the removed field and the added
ones.  Of the two measurability families, the actual-term one is a
consequence of the removed field, while the majorant-term one is not, so the
replacement is not a weakening in the logical sense.  Nothing here supplies
any measurability; that obligation is the recorded frontier.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-! ## Fixed-tail domination without a post-`L1` boundary -/

/-- The fixed-tail norm domination of one factorial series term uses only
the tail integrability of that one sector.  The published version takes a
complete post-`L1` boundary; this version is the same proof with the single
field it actually reads made explicit. -/
theorem actualErrorFactorialTailTerm_norm_le_physicalMajorant_of_tailIntegrable
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (tail_integrable :
      Definition538Equation517ActualErrorTailIntegralBoundary
        (sectors M support k))
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    ‖definition538Equation517ActualErrorFactorialTailTerm
        sectors M support k configuration‖ ≤
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration := by
  have marginalBound :=
    definition538Equation517ActualErrorTailMarginal_abs_le_physicalMajorant
      (sectors M support k) tail_integrable configuration
  have weightNonnegative : 0 ≤ ((k.factorial : ℝ)⁻¹) := by
    positivity
  unfold definition538Equation517ActualErrorFactorialTailTerm
  unfold definition538Equation517PhysicalMajorantFactorialTailTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg weightNonnegative]
  exact mul_le_mul_of_nonneg_left marginalBound weightNonnegative

/-! ## The majorant cross-tail boundary without a post-`L1` boundary -/

/-- The physical-majorant factorial tail family is an `L1` family, derived
from an explicit majorant `HasSum`, explicit tail integrability, the chart
identification, and equation-(5.32) upper integrability.  No completed
post-`L1` boundary is consumed, so this is usable while constructing one. -/
theorem definition538Equation517PhysicalMajorantFactorialTailNonroot_integralTsumBoundary_of_hasSum
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (realization_chart :
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀ k : ℕ,
      Definition538Equation517ActualErrorTailIntegralBoundary
        (sectors M support k))
    (physicalMajorant_hasSum : ∀ configuration : Boltzmann.Configuration d
        M.1.data.incidence.lineCount,
      HasSum
        (fun k : ℕ ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k configuration)
        (parameters.epsilon ^
            (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
          definition538Equation532PreviousUpperOutput data decomposition
            analytic i realizations M configuration))
    (termMeasurable : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot))) volume) :
    Definition538IntegralTsumBoundary volume
      (fun k (nonroot : MoleculeNonrootConfiguration d M.1.data) ↦
        definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, nonroot))) := by
  let retained : MoleculeNonrootConfiguration d M.1.data →
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
    fun nonroot ↦ assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling M.1 support.1)
      (root, nonroot)
  let term : ℕ → MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun k nonroot ↦
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k (retained nonroot)
  let upper : MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun nonroot ↦
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M (retained nonroot)

  have termHasSum : ∀ nonroot,
      HasSum (fun k ↦ term k nonroot) (upper nonroot) := by
    intro nonroot
    exact physicalMajorant_hasSum (retained nonroot)

  have termNonnegative : ∀ k nonroot, 0 ≤ term k nonroot := by
    intro k nonroot
    exact (norm_nonneg _).trans
      (actualErrorFactorialTailTerm_norm_le_physicalMajorant_of_tailIntegrable
        M support k (tail_integrable k) (retained nonroot))

  have upperIntegrable : Integrable upper volume := by
    have base := upperIntegrableFamily M root
    rw [realization_chart] at base
    exact base.const_mul
      (parameters.epsilon ^
        (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)))

  have boundary :=
    definition538IntegralTsumBoundary_of_nonnegative_hasSum_integrable_aestronglyMeasurable
      term upper (fun k ↦ by simpa only [term] using termMeasurable k)
        termNonnegative termHasSum upperIntegrable
  simpa only [term, retained] using boundary

/-! ## The actual-error cross-tail boundary -/

/-- The signed actual-error factorial tail family is an `L1` family, by norm
domination against the majorant family. -/
theorem definition538Equation517ActualErrorFactorialTailNonroot_integralTsumBoundary_of_hasSum
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (realization_chart :
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀ k : ℕ,
      Definition538Equation517ActualErrorTailIntegralBoundary
        (sectors M support k))
    (physicalMajorant_hasSum : ∀ configuration : Boltzmann.Configuration d
        M.1.data.incidence.lineCount,
      HasSum
        (fun k : ℕ ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k configuration)
        (parameters.epsilon ^
            (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
          definition538Equation532PreviousUpperOutput data decomposition
            analytic i realizations M configuration))
    (majorantMeasurable : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot))) volume)
    (actualMeasurable : ∀ k : ℕ,
      AEStronglyMeasurable
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          sectors M support root k) volume) :
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        sectors M support root) := by
  refine Definition538IntegralTsumBoundary.of_norm_le
    (definition538Equation517PhysicalMajorantFactorialTailNonroot_integralTsumBoundary_of_hasSum
      upperIntegrableFamily M support root realization_chart tail_integrable
        physicalMajorant_hasSum majorantMeasurable)
    actualMeasurable ?_
  intro k
  filter_upwards with nonroot
  have majorantNonnegative :
      0 ≤ definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling M.1 support.1)
          (root, nonroot)) :=
    (norm_nonneg _).trans
      (actualErrorFactorialTailTerm_norm_le_physicalMajorant_of_tailIntegrable
        M support k (tail_integrable k) _)
  rw [Real.norm_of_nonneg majorantNonnegative]
  exact actualErrorFactorialTailTerm_norm_le_physicalMajorant_of_tailIntegrable
    M support k (tail_integrable k) _

/-! ## The assembly with its cross-tail field derived -/

/-- Build the Tonelli paper-root post-`L1` assembly with `nonroot_integral_tsum`
proved rather than assumed.

The cross-tail `L1` field is derived from the retained-lift bridge, the
sector tail integrability, equation-(5.32) upper integrability and the two
per-tail single-variable measurability families.  It is not obtained from a
completed post-`L1` boundary, so the derivation is not circular. -/
def Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_aestronglyMeasurable
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (paperRootMajorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport paperRootMajorants)
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          realizations)
    (realization_chart : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ),
      Definition538Equation517ActualErrorTailIntegralBoundary
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow
          M support k))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (majorantMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (root : MoleculeRootConfiguration d M.1.data) (k : ℕ),
      AEStronglyMeasurable
        (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
              sources unsignedBlocks realizedSupport paperRootMajorants
              fullFlow)
            M support k
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot))) volume)
    (actualMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (root : MoleculeRootConfiguration d M.1.data) (k : ℕ),
      AEStronglyMeasurable
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          M support root k) volume) :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations where
  realizedSupport := realizedSupport
  paperRootMajorants := paperRootMajorants
  fullFlow := fullFlow
  bridge := bridge
  realization_chart := realization_chart
  tail_integrable := tail_integrable
  nonroot_integral_tsum := by
    intro M support root
    refine
      definition538Equation517ActualErrorFactorialTailNonroot_integralTsumBoundary_of_hasSum
        (decomposition := decomposition) (analytic := analytic)
        upperIntegrableFamily M support root (realization_chart M support)
        (fun k ↦ tail_integrable M support k) ?_
        (majorantMeasurable M support root)
        (actualMeasurable M support root)
    intro configuration
    simpa only
      [bridge.fixedTailMajorant_eq_unsignedPreviousFactorialTail
        compatibility realBoundary M support] using
      definition538Equation535UnsignedPreviousFactorialTailTerm_hasSum
        data decomposition analytic compatibility realBoundary i
          realizations M configuration

end

end Boltzmann.HardSphere
