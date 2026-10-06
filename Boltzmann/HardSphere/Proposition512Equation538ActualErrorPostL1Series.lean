module

public import Boltzmann.HardSphere.Proposition512Equation533ActualErrorOrbit
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorTailMarginal
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PostL1Series

/-!
# The actual-error post-L1 series after equation (5.38)

For one normalized exact error representative with `p` particle lines, the
shift `n = p - s + k` leaves the factorial coefficient `1 / k!`.  This file
forms the corresponding series of concrete equation-(5.17) actual-error tail
marginals and multiplies it by the exact post-`L1` factor
`epsilon ^ (p * (d - 1))`.

The equation-(5.17) physical majorant is still a full-carrier operator of the
form `unsignedBlock o complementFlow`.  Its identification, after tail
integration and summation, with the retained equation-(5.32) unsigned output
is therefore an explicit `HasSum` boundary.  In particular, no algebraic
linear operator is commuted with an integral or an infinite series here.

The actual series is not assumed summable.  Its summability and its pointwise
domination are derived from the majorant `HasSum` and the fixed-`k` descended
Definition-1.6 `O1` estimates.  A separate `L1` boundary justifies the later
non-root integral--series interchange.

The actual physical branch is parameterized by local conditional sectors for
normalized retained representatives with no links.  Each sector certifies
only its own fixed molecule and tail count.  Deriving the sectors coherently
from the global strict physical equation-(5.17) source is a separate next
module.  The resulting output is extended by zero to the complete exact-error
subtype outside that normalized no-link support.  This is bookkeeping needed
by the total equation-(5.33) output-family type; it is not a covariance or a
physical vanishing theorem for unsupported representatives.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable instance moleculeNonrootVolume_sigmaFinite
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## Physical equation-(5.17) sector families -/

/-- One concrete equation-(5.17) sector for every physically supported exact
error representative and every shifted tail count `k`.

The representative itself remains an argument.  In particular, a non-root
permutation appearing in the Remark-5.13 orbit is not normalized again or
replaced by another physical carrier.  A normalized representative with
initial links is outside this family and creates no sector or analytic
obligation. -/
abbrev Definition538Equation517PhysicalActualErrorSectorFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i) :=
  (M : Definition57ExactFError
    (parameters.definition57ParametersAt i) (i.1 + 1) s) →
  Definition538Equation517ActualErrorPhysicalSupport M →
  (k : ℕ) →
  Definition538Equation517ActualErrorSector data i family M k

/-- Compatibility name for the physical sector family.  Despite the older
name, its proof argument now certifies both normalization and absence of
initial links. -/
abbrev Definition538Equation517NormalizedActualErrorSectorFamily :=
  @Definition538Equation517PhysicalActualErrorSectorFamily

/-- The former all-normalized generic sector-family shape.  Its values are
explicitly legacy generic payloads, not operative local physical sectors.
This type is kept only to state the safe one-way adapter below. -/
abbrev Definition538Equation517LegacyAllNormalizedActualErrorSectorFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i) :=
  (M : Definition57ExactFError
    (parameters.definition57ParametersAt i) (i.1 + 1) s) →
  Remark513NormalizedLabelSet M.1 →
  (k : ℕ) →
  Definition538Equation517LegacyGenericActualErrorSector data i family M k

/-- Restrict a legacy all-normalized generic family to physical support.
There is intentionally no reverse adapter, since that would recreate sector
obligations for linked representatives. -/
def definition538Equation517PhysicalActualErrorSectorFamilyOfLegacy
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517LegacyAllNormalizedActualErrorSectorFamily
      (s := s) data i family) :
    Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
  fun M support k ↦
    (sectors M support.1 k).toActualErrorSector support.2

/-! ## Fixed-tail factorial terms -/

/-- The exact `1 / k!`-weighted actual-error tail marginal remaining after
the lower-bound shift in equation (5.38). -/
def definition538Equation517ActualErrorFactorialTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    definition538Equation517ActualErrorTailMarginal
      (sectors M support k) configuration

/-- The distinct `1 / k!`-weighted full equation-(5.17) physical-majorant
tail marginal.  This term has no equation-(5.32) interpretation by
definition. -/
def definition538Equation517PhysicalMajorantFactorialTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    definition538Equation517PhysicalMajorantTailMarginal
      (sectors M support k) configuration

/-! ## Genuine tail-series expressions -/

/-- The actual-error factorial tail series on one normalized retained
carrier.  Its summability is derived below from the majorant boundary. -/
noncomputable def definition538Equation517ActualErrorTailSeries
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  fun configuration ↦
    ∑' k : ℕ,
      definition538Equation517ActualErrorFactorialTailTerm
        sectors M support k configuration

/-- The factorial series of the full equation-(5.17) physical-majorant tail
marginals. -/
noncomputable def definition538Equation517PhysicalMajorantTailSeries
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  fun configuration ↦
    ∑' k : ℕ,
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration

/-! ## Exact post-L1 scaling and physical-support zero extension -/

/-- The factor which turns the unscaled grand-canonical tail series at
`p = |M|_p` into a retained post-`L1` output. -/
def definition538Equation517PostL1ParticleRescaling
    (d : ℕ) (epsilon : ℝ)
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s) : ℝ :=
  epsilon ^ (M.1.data.incidence.particleLineNumber * (d - 1))

/-- The epsilon-scaled actual-error output on one normalized exact
representative.  The outer `1 / (p - s)!` from Remark 5.13 is deliberately
absent. -/
noncomputable def definition538Equation517NormalizedPostL1ActualOutput
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  fun configuration ↦
    definition538Equation517PostL1ParticleRescaling
        d parameters.epsilon M *
      definition538Equation517ActualErrorTailSeries
        sectors M support configuration

/-- Extend the normalized no-link actual-error construction by zero to the
complete exact-error subtype expected by the equation-(5.33) output API.
The zero branch is a support extension, not a physical vanishing claim. -/
noncomputable def definition538Equation517PostL1ActualOutput
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family) :
    Definition57ExactFErrorEquation533PostL1ActualOutputFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s :=
  by
    classical
    exact fun M configuration ↦
      if support : Definition538Equation517ActualErrorPhysicalSupport M then
        definition538Equation517NormalizedPostL1ActualOutput
          sectors M support configuration
      else
        0

theorem definition538Equation517PostL1ActualOutput_of_normalized_noLinks
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0) :
    definition538Equation517PostL1ActualOutput sectors M =
      definition538Equation517NormalizedPostL1ActualOutput
        sectors M ⟨normalized, noLinks⟩ := by
  funext configuration
  have support : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨normalized, noLinks⟩
  simp only [definition538Equation517PostL1ActualOutput, dite_eq_left support]

theorem definition538Equation517PostL1ActualOutput_of_not_normalized
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1) :
    definition538Equation517PostL1ActualOutput sectors M = 0 := by
  funext configuration
  have notSupport : ¬ Definition538Equation517ActualErrorPhysicalSupport M :=
    fun support ↦ notNormalized support.1
  simp only [definition538Equation517PostL1ActualOutput,
    dite_eq_right notSupport, Pi.zero_apply]

theorem definition538Equation517PostL1ActualOutput_of_linkCount_ne_zero
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (hasLinks : M.1.data.incidence.linkCount ≠ 0) :
    definition538Equation517PostL1ActualOutput sectors M = 0 := by
  funext configuration
  have notSupport : ¬ Definition538Equation517ActualErrorPhysicalSupport M :=
    fun support ↦ hasLinks support.2
  simp only [definition538Equation517PostL1ActualOutput,
    dite_eq_right notSupport, Pi.zero_apply]

/-! ## The distinct retained equation-(5.32) target -/

/-- The equation-(5.32) unsigned realization applied to the absolute value
of the preceding truncated correlation.  This is not the full-carrier
equation-(5.17) physical majorant. -/
def definition538Equation532PreviousUpperOutput
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (i : Fin parameters.L)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  (realizations M).unsignedOperator
    (fun zPrime ↦
      |definition57Equation532Input
        (definition533PreviousTruncatedDensity
          data decomposition analytic i)
        (definition57ExactFErrorToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s M)
        parameters.positiveLayerWidth zPrime|)

/-- Restrict one factorial-weighted actual tail marginal to the non-root
carrier above a fixed molecule root in the normalized physical chart. -/
def definition538Equation517ActualErrorFactorialTailNonrootTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) : MoleculeNonrootConfiguration d M.1.data → ℝ :=
  fun nonroot ↦
    definition538Equation517ActualErrorFactorialTailTerm sectors M
      support k
      (assembleMoleculeConfiguration
        (remark513PhysicalNormalizedLineLabeling M.1 support.1)
        (root, nonroot))

/-! ## Explicit analytic and cross-carrier boundary -/

/-- The exact remaining boundary for assembling the fixed-tail actual-error
marginals into a post-`L1` output.

The `physicalMajorant_hasSum` field is the hard cross-carrier statement.  It
must eventually combine complementary-flow `L1` invariance, normalized tail
coordinates, identification of the supplied full-carrier unsigned block,
and the equation-(5.35) series.  It is not an operator equality and it does
not follow from algebraic linearity alone. -/
structure Definition538Equation517ActualErrorPostL1Boundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Prop where
  realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
    (realizations M).flow.dynamics.labels =
      remark513PhysicalNormalizedLineLabeling M.1 support.1
  tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M) k,
    Definition538Equation517ActualErrorTailIntegralBoundary
      (sectors M support k)
  physicalMajorant_hasSum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      configuration,
    HasSum
      (fun k : ℕ ↦
        definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k configuration)
      (parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration)
  nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        sectors M support root)

namespace Definition538Equation517ActualErrorPostL1Boundary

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

/-! ## Fixed-tail domination and genuine summability -/

/-- Multiplying the fixed-tail descended `O1` estimate by the nonnegative
coefficient `1 / k!` gives the exact norm majorant for one series term. -/
theorem actualErrorFactorialTailTerm_norm_le_physicalMajorant
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    ‖definition538Equation517ActualErrorFactorialTailTerm
        sectors M support k configuration‖ ≤
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration := by
  have marginalBound :=
    definition538Equation517ActualErrorTailMarginal_abs_le_physicalMajorant
      (sectors M support k) (boundary.tail_integrable M support k)
        configuration
  have weightNonnegative : 0 ≤ ((k.factorial : ℝ)⁻¹) := by
    positivity
  unfold definition538Equation517ActualErrorFactorialTailTerm
  unfold definition538Equation517PhysicalMajorantFactorialTailTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg weightNonnegative]
  exact mul_le_mul_of_nonneg_left marginalBound weightNonnegative

/-- The hard cross-carrier boundary supplies a genuine sum of the physical
majorant series with the exact inverse correlation rescaling. -/
theorem physicalMajorantTailSeries_hasSum_inverseRescaledUpperOutput
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    HasSum
      (fun k : ℕ ↦
        definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k configuration)
      (parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration) :=
  boundary.physicalMajorant_hasSum M support configuration

/-- The physical-majorant factorial series is genuinely summable. -/
theorem physicalMajorantTailSeries_summable
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    Summable fun k : ℕ ↦
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration :=
  (boundary.physicalMajorantTailSeries_hasSum_inverseRescaledUpperOutput
    M support configuration).summable

/-- The named physical-majorant `tsum` equals the inverse-rescaled retained
equation-(5.32) unsigned output. -/
theorem physicalMajorantTailSeries_eq_inverseRescaledUpperOutput
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    definition538Equation517PhysicalMajorantTailSeries
        sectors M support configuration =
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration := by
  exact
    (boundary.physicalMajorantTailSeries_hasSum_inverseRescaledUpperOutput
      M support configuration).tsum_eq

/-- Actual-series summability is derived from the majorant `HasSum` and the
fixed-tail `O1` estimate; it is not a field of the boundary. -/
theorem actualErrorTailSeries_summable
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    Summable fun k : ℕ ↦
      definition538Equation517ActualErrorFactorialTailTerm
        sectors M support k configuration := by
  exact (boundary.physicalMajorantTailSeries_summable
    M support configuration).of_norm_bounded
      (fun k ↦ boundary.actualErrorFactorialTailTerm_norm_le_physicalMajorant
        M support k configuration)

/-- The named actual-error `tsum` is a genuine sum. -/
theorem actualErrorTailSeries_hasSum
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    HasSum
      (fun k : ℕ ↦
        definition538Equation517ActualErrorFactorialTailTerm
          sectors M support k configuration)
      (definition538Equation517ActualErrorTailSeries
        sectors M support configuration) := by
  exact (boundary.actualErrorTailSeries_summable
    M support configuration).hasSum

/-- The absolute actual tail-series value is bounded by the exact target of
the physical-majorant `HasSum`. -/
theorem actualErrorTailSeries_abs_le_inverseRescaledUpperOutput
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    |definition538Equation517ActualErrorTailSeries
        sectors M support configuration| ≤
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration := by
  simpa only [Real.norm_eq_abs] using
    (boundary.actualErrorTailSeries_hasSum M support configuration).norm_le_of_bounded
      (boundary.physicalMajorantTailSeries_hasSum_inverseRescaledUpperOutput
        M support configuration)
      (fun k ↦ boundary.actualErrorFactorialTailTerm_norm_le_physicalMajorant
        M support k configuration)

/-! ## Epsilon cancellation and output domination -/

/-- The positive post-`L1` particle rescaling cancels the inverse
grand-canonical rescaling in the majorant-series boundary. -/
theorem postL1ParticleRescaling_mul_inverseRescaling
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    definition538Equation517PostL1ParticleRescaling
        d parameters.epsilon M *
      parameters.epsilon ^
        (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) =
      1 := by
  rw [mul_comm]
  exact definition538_inverseEpsilonRescaling_mul_epsilonRescaling
    (d := d) (m := M.1.data.incidence.particleLineNumber)
      parameters.epsilon_positive

/-- On a physically supported representative, the epsilon-scaled actual
output is pointwise dominated by the retained equation-(5.32) unsigned
output. -/
theorem normalizedPostL1ActualOutput_abs_le_upperOutput
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    |definition538Equation517NormalizedPostL1ActualOutput
        sectors M support configuration| ≤
      definition538Equation532PreviousUpperOutput data decomposition
        analytic i realizations M configuration := by
  have seriesBound :=
    boundary.actualErrorTailSeries_abs_le_inverseRescaledUpperOutput
      M support configuration
  have scalePositive :
      0 < definition538Equation517PostL1ParticleRescaling
        d parameters.epsilon M := by
    unfold definition538Equation517PostL1ParticleRescaling
    exact pow_pos parameters.epsilon_positive _
  unfold definition538Equation517NormalizedPostL1ActualOutput
  rw [abs_mul, abs_of_pos scalePositive]
  calc
    definition538Equation517PostL1ParticleRescaling d parameters.epsilon M *
        |definition538Equation517ActualErrorTailSeries
          sectors M support configuration| ≤
      definition538Equation517PostL1ParticleRescaling d parameters.epsilon M *
        (parameters.epsilon ^
            (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
          definition538Equation532PreviousUpperOutput data decomposition
            analytic i realizations M configuration) :=
      mul_le_mul_of_nonneg_left seriesBound scalePositive.le
    _ = definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration := by
      rw [← mul_assoc,
        postL1ParticleRescaling_mul_inverseRescaling
          (d := d) (parameters := parameters) (i := i) M,
        one_mul]

/-- The retained equation-(5.32) unsigned output is nonnegative on the
absolute preceding input.  This also controls the zero-extension branch. -/
theorem equation532PreviousUpperOutput_nonnegative
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    0 ≤ definition538Equation532PreviousUpperOutput data decomposition
      analytic i realizations M configuration := by
  unfold definition538Equation532PreviousUpperOutput
  rw [(realizations M).unsignedOperator_eq_absoluteAssociatedTransportOperator]
  apply absoluteAssociatedTransportOperator_nonneg_of_nonneg
  intro zPrime
  exact abs_nonneg _

/-- The zero-extended output supplies the exact pointwise-domination
interface consumed by the existing equation-(5.33) actual-orbit module. -/
theorem postL1ActualOutput_domination
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations) :
    Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      (definition538Equation517PostL1ActualOutput sectors) := by
  intro M configuration
  by_cases normalized : Remark513NormalizedLabelSet M.1
  · by_cases noLinks : M.1.data.incidence.linkCount = 0
    · rw [definition538Equation517PostL1ActualOutput_of_normalized_noLinks
        sectors M normalized noLinks]
      let support : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, noLinks⟩
      exact boundary.normalizedPostL1ActualOutput_abs_le_upperOutput
        M support configuration
    · rw [definition538Equation517PostL1ActualOutput_of_linkCount_ne_zero
        sectors M noLinks, Pi.zero_apply, abs_zero]
      exact equation532PreviousUpperOutput_nonnegative
        (data := data) (decomposition := decomposition) (analytic := analytic)
        (i := i) (realizations := realizations) M configuration
  · rw [definition538Equation517PostL1ActualOutput_of_not_normalized
      sectors M normalized, Pi.zero_apply, abs_zero]
    exact equation532PreviousUpperOutput_nonnegative
      (data := data) (decomposition := decomposition) (analytic := analytic)
      (i := i) (realizations := realizations) M configuration

/-! ## Non-root integrability and the justified integral--series exchange -/

/-- The unscaled actual factorial tail series is genuinely integrable on
every physically supported fixed-root non-root slice. -/
theorem actualErrorTailSeries_nonroot_integrable
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
        ∑' k : ℕ,
          definition538Equation517ActualErrorFactorialTailNonrootTerm
            sectors M support root k nonroot) :=
  (boundary.nonroot_integral_tsum M support root).integrable_tsum

/-- The epsilon-scaled normalized output is integrable in the exact chart
stored by the equation-(5.32) realization. -/
theorem normalizedPostL1ActualOutput_nonroot_integrable
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
        definition538Equation517NormalizedPostL1ActualOutput
          sectors M support
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels (root, nonroot))) := by
  rw [boundary.realization_chart M support]
  have seriesIntegrable :=
    boundary.actualErrorTailSeries_nonroot_integrable M support root
  have scaledIntegrable := seriesIntegrable.const_mul
    (definition538Equation517PostL1ParticleRescaling
      d parameters.epsilon M)
  simpa only [definition538Equation517NormalizedPostL1ActualOutput,
    definition538Equation517ActualErrorTailSeries,
    definition538Equation517ActualErrorFactorialTailNonrootTerm] using
      scaledIntegrable

/-- The zero-extended output supplies the exact non-root integrability
interface consumed by the equation-(5.33) actual associated integral. -/
theorem postL1ActualOutput_integrableFamily
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations) :
    Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
      (parameters.definition57ParametersAt i) s realizations
      (definition538Equation517PostL1ActualOutput sectors) := by
  intro M root
  by_cases normalized : Remark513NormalizedLabelSet M.1
  · by_cases noLinks : M.1.data.incidence.linkCount = 0
    · rw [definition538Equation517PostL1ActualOutput_of_normalized_noLinks
        sectors M normalized noLinks]
      let support : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, noLinks⟩
      exact boundary.normalizedPostL1ActualOutput_nonroot_integrable
        M support root
    · rw [definition538Equation517PostL1ActualOutput_of_linkCount_ne_zero
        sectors M noLinks]
      simp only [Pi.zero_apply]
      exact integrable_zero _ ℝ volume
  · rw [definition538Equation517PostL1ActualOutput_of_not_normalized
      sectors M normalized]
    simp only [Pi.zero_apply]
    exact integrable_zero _ ℝ volume

/-- Exact non-root integral--series interchange for the unscaled actual
factorial tail terms. -/
theorem integral_actualErrorTailSeries_eq_tsum_integral
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    (∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
        ∑' k : ℕ,
          definition538Equation517ActualErrorFactorialTailNonrootTerm
            sectors M support root k nonroot ∂volume) =
      ∑' k : ℕ,
        ∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
          definition538Equation517ActualErrorFactorialTailNonrootTerm
            sectors M support root k nonroot ∂volume :=
  (boundary.nonroot_integral_tsum M support root).integral_tsum_eq_tsum_integral

/-- The normalized post-`L1` output has the exact epsilon-scaled sum of
non-root term integrals.  This theorem uses the stored `L1` boundary rather
than commuting an integral with `tsum` formally. -/
theorem normalizedPostL1ActualOutput_integral_eq_rescaling_mul_tsum_integral
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    (∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
        definition538Equation517NormalizedPostL1ActualOutput
          sectors M support
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels (root, nonroot)) ∂volume) =
      definition538Equation517PostL1ParticleRescaling
          d parameters.epsilon M *
        ∑' k : ℕ,
          ∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              sectors M support root k nonroot ∂volume := by
  rw [boundary.realization_chart M support]
  unfold definition538Equation517NormalizedPostL1ActualOutput
  rw [integral_const_mul]
  congr 1
  simpa only [definition538Equation517ActualErrorTailSeries,
    definition538Equation517ActualErrorFactorialTailNonrootTerm] using
      boundary.integral_actualErrorTailSeries_eq_tsum_integral
        M support root

/-! ## The epsilon ledger in the normalized actual raw term -/

/-- The equation-(5.32) associated-integral factor times the post-`L1`
particle rescaling is exactly the root rescaling printed before equation
(5.38). -/
theorem associatedIntegralFactor_mul_postL1ParticleRescaling_eq_rootRescaling
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    associatedIntegralEpsilonFactor d M.1.data parameters.epsilon *
        definition538Equation517PostL1ParticleRescaling
          d parameters.epsilon M =
      parameters.epsilon ^ (s * (d - 1)) := by
  have prefactorIdentity :=
    definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor
      (d := d) parameters.epsilon_positive M.1 s
      (definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s M)
  unfold definition538Equation517PostL1ParticleRescaling
  rw [← prefactorIdentity, mul_assoc]
  rw [definition538_inverseEpsilonRescaling_mul_epsilonRescaling
    (d := d) (m := M.1.data.incidence.particleLineNumber)
      parameters.epsilon_positive, mul_one]

/-- On one normalized no-link representative, the concrete actual associated
integral is exactly the root-rescaled sum of integrated `1 / k!` tail
marginals.  The later `1 / (p - s)!` remains outside this raw term in the
Remark-5.13 orbit definition. -/
theorem postL1ActualRawTerm_eq_rootRescaling_mul_tsum_integral
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation533PostL1ActualRawTerm
        (parameters.definition57ParametersAt i) s realizations
        (definition538Equation517PostL1ActualOutput sectors)
        boundary.postL1ActualOutput_integrableFamily M z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          ∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              sectors M ⟨normalized, noLinks⟩
              (remark513PaperConfigurationToMoleculeRoot M.1 s
                (definition57ExactFError_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s M) z)
              k nonroot ∂volume := by
  let support : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨normalized, noLinks⟩
  let root : MoleculeRootConfiguration d M.1.data :=
    remark513PaperConfigurationToMoleculeRoot M.1 s
      (definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s M) z
  unfold definition57ExactFErrorEquation533PostL1ActualRawTerm
  rw [definition538Equation517PostL1ActualOutput_of_normalized_noLinks
    sectors M normalized noLinks]
  change associatedIntegralEpsilonFactor d M.1.data parameters.epsilon *
      (∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
        definition538Equation517NormalizedPostL1ActualOutput
          sectors M support
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels (root, nonroot)) ∂volume) =
    parameters.epsilon ^ (s * (d - 1)) *
      ∑' k : ℕ,
        ∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
          definition538Equation517ActualErrorFactorialTailNonrootTerm
            sectors M support root k nonroot ∂volume
  rw [boundary.normalizedPostL1ActualOutput_integral_eq_rescaling_mul_tsum_integral
    M support root]
  rw [← mul_assoc,
    associatedIntegralFactor_mul_postL1ParticleRescaling_eq_rootRescaling
      (d := d) (s := s) (parameters := parameters) (i := i) M]

end Definition538Equation517ActualErrorPostL1Boundary

end

end Boltzmann.HardSphere
