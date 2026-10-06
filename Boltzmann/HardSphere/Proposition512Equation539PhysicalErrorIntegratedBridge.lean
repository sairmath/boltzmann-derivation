module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalTailBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPostL1

/-!
# Signed exact-error physical integration bridge for equation (5.39)

This file joins the signed exact-error physical tail collapse from equation
(5.38) to the physical retained-coordinate form of equation (5.39), for one
fixed `Definition511FError` class and one fixed raw retained representative.

The source is the genuine shifted series of coupled physical terms.  Every
residual-placement term already applies its concrete retained Penrose
operator to the normalized pushforward of the physical marginal before
evaluation.  The remaining termwise boundary is therefore only the exact
cross-placement covariance and tail identification with the `k`-th signed
correlation summand; it does not insert a missing operator into an uncoupled
scalar.  A separate compatibility states exactly that this algebraic
Penrose operator commutes with the resulting infinite `tsum`; this property
is not automatic for an arbitrary `Module.End` on a function space.  The
target is then the physical exact-error post-`L1` pullback already identified
with the signed equation-(5.32) associated integral.

For the integrated statement, every shifted term is required to be Bochner
integrable on the non-root coordinates, and the series of its integrated
norms must be summable.  The generic equation-(5.38) integral--`tsum`
boundary then proves both genuine integrability and the exact interchange.

This is only the signed auxiliary exact-error recurrence branch.  It is
neither the unsigned upper error of Definition 5.11 nor the actual
recurrence error.  The construction is a conditional fixed-class covariance
and post-collapse mapping bridge: it does not prove the remaining
cross-placement termwise identification, any outer Definition-5.11 class
sum, orbit normalization, global equation-(5.39) boundary, or Proposition
5.12.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- Finite products of the phase-space volume are sigma-finite on every
molecule non-root carrier. -/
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

/-! ## Fixed representative and physical collapsed terms -/

/-- The exact one-layer molecule obtained by forgetting the physical
certificate and label placement of a fixed raw signed exact-error retained
representative. -/
abbrev definition539PhysicalErrorRetainedMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) :
    Definition57OneLayerMolecule ell :=
  definition57ExactFErrorToOneLayerMolecule parameters ell s
    (definition510Equation517PhysicalErrorRetainedToExactFError retained)

/-- The literal retained physical configuration carrier of one fixed raw
signed exact-error retained representative. -/
abbrev Definition539PhysicalErrorRetainedConfiguration
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) :=
  Definition51ComplementConfiguration d
    (definition538PhysicalRetainedComplementParticleSubset
      (definition510Equation517PhysicalRetainedClass retained.1))

/-- For every configuration of the target retained representative, choose
the literal retained configurations used by every ambient tail subset and
residual placement fiber in the collapsed physical series.  This is data,
not a claim that the choices are canonical or quotient-independent. -/
abbrev Definition539PhysicalErrorCollapsedConfigurationAssignment
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (i : Fin parameters.L)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
  Definition539PhysicalErrorRetainedConfiguration (d := d) target →
    Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class

/-- The fixed-target input obtained after transporting the concrete coupled
physical collapse to the chosen representative, but before applying that
representative's retained Penrose operator.  Its provenance and its
identification with the signed tail summand are separate boundary fields. -/
abbrev Definition539PhysicalErrorPostCollapseInputFamily
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (i : Fin parameters.L)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
  ℕ → Definition57Function
    (Boltzmann.Configuration d target.1.1.data.incidence.lineCount)

/-- The `k`-th term after the exact lower-bound shift
`n = |M|_p - s + k`, evaluated at one target retained configuration. -/
def definition539PhysicalErrorShiftedCollapsedTailTerm
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (configurations :
      Definition539PhysicalErrorCollapsedConfigurationAssignment
        (d := d) i definition511Class target)
    (k : ℕ)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target) : ℝ :=
  definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
    definition511Class (configurations configuration)
    (definition537Definition511FErrorParticleCount definition511Class - s + k)

/-- The original fixed-class physical collapsed series, before replacing
its ambient tail index by the shifted index. -/
def definition539PhysicalErrorCollapsedTailPullback
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (configurations :
      Definition539PhysicalErrorCollapsedConfigurationAssignment
        (d := d) i definition511Class target) :
    Definition539PhysicalErrorRetainedConfiguration (d := d) target → ℝ :=
  fun configuration ↦
    ∑' n,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class (configurations configuration) n

/-- Restrict one shifted collapsed term to a fixed root configuration and
the variable non-root physical chart of the target representative. -/
def definition539PhysicalErrorShiftedCollapsedNonrootTerm
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (configurations :
      Definition539PhysicalErrorCollapsedConfigurationAssignment
        (d := d) i definition511Class target)
    (root : MoleculeRootConfiguration d target.1.1.data)
    (k : ℕ) :
    MoleculeNonrootConfiguration d target.1.1.data → ℝ :=
  fun nonroot ↦
    definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
      definition511Class target configurations k
      (definition538PhysicalRetainedAssembleRootNonrootConfiguration
        target.1 (root, nonroot))

/-! ## Exact representative boundaries -/

/-- The fixed raw retained representative belongs to the displayed
`Definition511FError` class after forgetting its strict physical label
placement. -/
def Definition539PhysicalErrorRepresentativeMatchesClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (definition511Class : Definition511FError parameters ell s)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) : Prop :=
  definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
      ⟨definition510Equation517PhysicalRetainedClass target.1, target.2⟩ =
    definition511Class

/-- The exact infinite-series compatibility still required from the fixed
retained Penrose operator.  The scalar post-`L1` input series is already
summable; this condition says that applying the algebraic operator commutes
with its `tsum`, after the exact physical coordinate pullback. -/
def Definition539PhysicalErrorPenrosePostL1TsumCompatibility
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling target.1.1.data.incidence) : Prop :=
  ∀ configuration :
      Definition539PhysicalErrorRetainedConfiguration (d := d) target,
    (∑' k,
      definition538PhysicalErrorRetainedPostL1SummandPullback data
        realBoundary i
        penrose target labels k configuration) =
      definition539PhysicalErrorRetainedPostL1Pullback data realBoundary i
        penrose target labels configuration

/-- The fixed-class and fixed-representative post-collapse hypotheses.  The
fields distinguish operator placement, input-level tail identification,
equation-(5.32) integrability, termwise non-root integrability, and the
integrated norm majorant.  Infinite-series continuity of the Penrose
operator is deliberately not a field: it is passed only to the later
whole-series theorems that use it. -/
structure Definition539PhysicalErrorIntegratedBridgeBoundary
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling target.1.1.data.incidence)
    (configurations :
      Definition539PhysicalErrorCollapsedConfigurationAssignment
        (d := d) i definition511Class target)
    (postCollapseInput :
      Definition539PhysicalErrorPostCollapseInputFamily
        (d := d) i target) : Prop where
  /-- The target representative lies over the fixed signed exact-error
  `Definition511FError` class. -/
  representative_matches_class :
    Definition539PhysicalErrorRepresentativeMatchesClass
      definition511Class target
  /-- Every configuration-dependent collapsed physical tail is genuine. -/
  collapsed_boundary : ∀ configuration,
    Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class (configurations configuration)
  /-- Transport the actual coupled residual/subset aggregate, whose source
  factors already contain their retained Penrose operators, to the target
  representative with the target Penrose operator still visibly outside the
  post-collapse input. -/
  retained_operator_placement : ∀ configuration k,
    definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
        definition511Class target configurations k configuration =
      definition538PhysicalRetainedNormalizedPullback target.1 labels
        (penrose (definition539PhysicalErrorRetainedMolecule target)
          (postCollapseInput k)) configuration
  /-- At fixed `k`, the transported post-collapse input is exactly the signed
  tail-density summand.  This is an input-level premise, not an equality
  inserted after application of the Penrose operator. -/
  postCollapse_input_identification : ∀ k configuration,
    postCollapseInput k configuration =
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        target.1.1.data.incidence.lineCount configuration k
  /-- The preceding-input equation-(5.32) integrand is genuine on every
  fixed root slice. -/
  equation532_integrable : Definition57Equation532SignedIntegrable penrose
    (definition539PhysicalErrorRetainedMolecule target)
    parameters.positiveLayerWidth
    (definition533PreviousTruncatedDensity data boundary analytic i) labels
  /-- Every shifted physical collapsed term is Bochner integrable on each
  fixed-root non-root slice. -/
  shifted_term_integrable : ∀ root k,
    Integrable
      (definition539PhysicalErrorShiftedCollapsedNonrootTerm data i
        penrose definition511Class target configurations root k)
  /-- The integrated non-root norms form a summable majorant on every fixed
  root slice. -/
  shifted_integral_norm_summable : ∀ root,
    Summable fun k ↦
      ∫ nonroot,
        ‖definition539PhysicalErrorShiftedCollapsedNonrootTerm data i
          penrose definition511Class target configurations root k nonroot‖
          ∂volume

namespace Definition539PhysicalErrorIntegratedBridgeBoundary

variable {d s Ntarget : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {boundary : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data boundary}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {definition511Class : Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {target : Definition510Equation517PhysicalErrorRetainedRepresentative
    Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i)}
  {labels : NormalizedLineLabeling target.1.1.data.incidence}
  {configurations :
    Definition539PhysicalErrorCollapsedConfigurationAssignment
      (d := d) i definition511Class target}
  {postCollapseInput :
    Definition539PhysicalErrorPostCollapseInputFamily (d := d) i target}

/-! ## Derived structural and pointwise facts -/

/-- Class matching already forces the Definition-5.11 particle count to be
the particle-line count of the fixed raw representative. -/
theorem particleCount_eq_target
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput) :
    definition537Definition511FErrorParticleCount definition511Class =
      target.1.1.data.incidence.particleLineNumber := by
  let targetClass : Definition510Equation517PhysicalErrorRetainedClass
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i) :=
    ⟨definition510Equation517PhysicalRetainedClass target.1, target.2⟩
  have countEq :=
    definition537_physicalErrorRetainedParticleCount_eq_definition511
      targetClass
  have classEq :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          targetClass = definition511Class :=
    bridge.representative_matches_class
  rw [classEq] at countEq
  simpa [targetClass] using countEq.symm

/-- Positivity stored in the grand-canonical parameters proves that the
root-rescaling factor used below is nonzero; no extra cancellation premise is
needed. -/
theorem rootRescaling_ne_zero
    (_bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput) :
    parameters.epsilon ^ (s * (d - 1)) ≠ 0 := by
  exact pow_ne_zero _ parameters.epsilon_positive.ne'

/-- The scalar post-`L1` input tail is genuinely summable at every exact
target configuration.  Thus the explicit Penrose compatibility field is
only an operator/`tsum` interchange premise. -/
theorem scalarPostL1Input_summable
    (_bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (configuration : Boltzmann.Configuration d
      target.1.1.data.incidence.lineCount) :
    Summable fun k ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        target.1.1.data.incidence.lineCount configuration k := by
  exact realBoundary.signed_series_summable
    (definition48PreviousLayerOfFin i)
    target.1.1.data.incidence.lineCount configuration

/-- The actual coupled operator-placement boundary and the input-level tail
identity imply the canonical fixed-`k` Penrose pullback equality.  No
infinite series is commuted with the Penrose operator in this theorem. -/
theorem shifted_termwise_identification
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target)
    (k : ℕ) :
    definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
        definition511Class target configurations k configuration =
      definition538PhysicalErrorRetainedPostL1SummandPullback data
        realBoundary i
        penrose target labels k configuration := by
  have inputEq : postCollapseInput k =
      fun z : Boltzmann.Configuration d
          ((definition539PhysicalErrorRetainedMolecule target).molecule.data.incidence.lineCount) ↦
        definition48TruncatedSignedCorrelationSummand data
          (definition48PreviousLayerOfFin i)
          ((definition539PhysicalErrorRetainedMolecule target).molecule.data.incidence.lineCount)
          z k := by
    funext z
    exact bridge.postCollapse_input_identification k z
  have placed := bridge.retained_operator_placement configuration k
  rw [inputEq] at placed
  unfold definition538PhysicalErrorRetainedPostL1SummandPullback
  exact placed

/-- The exact physical lower-bound shift, now pointwise in the target
retained configuration. -/
theorem collapsedTailPullback_eq_shifted
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target) :
    definition539PhysicalErrorCollapsedTailPullback data i penrose
        definition511Class target configurations configuration =
      ∑' k,
        definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
          definition511Class target configurations k configuration := by
  exact (bridge.collapsed_boundary configuration).tsum_fixedAmbient_eq_shifted

/-- The shifted physical series is genuinely summable at every target
configuration. -/
theorem shiftedCollapsedTail_summable
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target) :
    Summable fun k ↦
      definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
        definition511Class target configurations k configuration := by
  exact
    (bridge.collapsed_boundary configuration).shiftedFixedAmbient_summable

/-- Termwise physical identification makes the retained Penrose summand
pullbacks genuinely summable. -/
theorem postL1SummandPullbacks_summable
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target) :
    Summable fun k ↦
      definition538PhysicalErrorRetainedPostL1SummandPullback data
        realBoundary i
        penrose target labels k configuration := by
  exact (bridge.shiftedCollapsedTail_summable configuration).congr
    (bridge.shifted_termwise_identification configuration)

/-- The complete fixed-class collapsed tail is pointwise the signed
exact-error physical post-`L1` Penrose pullback.  Both series are genuine by
the previous theorems; the only non-derived step is the explicit Penrose
`tsum` compatibility. -/
theorem collapsedTailPullback_eq_physicalPostL1
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target labels)
    (configuration : Definition539PhysicalErrorRetainedConfiguration
      (d := d) target) :
    definition539PhysicalErrorCollapsedTailPullback data i penrose
        definition511Class target configurations configuration =
      definition539PhysicalErrorRetainedPostL1Pullback data realBoundary i
        penrose target labels configuration := by
  calc
    definition539PhysicalErrorCollapsedTailPullback data i penrose
        definition511Class target configurations configuration =
      ∑' k,
        definition539PhysicalErrorShiftedCollapsedTailTerm data i penrose
          definition511Class target configurations k configuration :=
      bridge.collapsedTailPullback_eq_shifted configuration
    _ = ∑' k,
        definition538PhysicalErrorRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k configuration := by
      exact tsum_congr (bridge.shifted_termwise_identification configuration)
    _ = definition539PhysicalErrorRetainedPostL1Pullback data realBoundary i
        penrose target labels configuration :=
      penroseContinuity configuration

/-- Fixed-root form of the exact lower-bound shift on the physical non-root
chart. -/
theorem collapsedTailNonrootSlice_eq_shifted
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data)
    (nonroot : MoleculeNonrootConfiguration d target.1.1.data) :
    definition538PhysicalRetainedNonrootSlice target.1
        (definition539PhysicalErrorCollapsedTailPullback data i penrose
          definition511Class target configurations) root nonroot =
      ∑' k,
        definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
          definition511Class target configurations root k nonroot := by
  exact bridge.collapsedTailPullback_eq_shifted
    (definition538PhysicalRetainedAssembleRootNonrootConfiguration
      target.1 (root, nonroot))

/-! ## Genuine non-root integration -/

/-- Instantiate the generic integral--`tsum` boundary on the shifted
physical collapsed terms at one fixed root configuration. -/
theorem toIntegralTsumBoundary
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    Definition538IntegralTsumBoundary volume
      (fun k ↦
        definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
          definition511Class target configurations root k) where
  term_integrable := bridge.shifted_term_integrable root
  integral_norm_summable := bridge.shifted_integral_norm_summable root

/-- The pointwise shifted collapsed tail is genuinely integrable on the
non-root coordinates. -/
theorem shiftedCollapsedTail_nonroot_integrable
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    Integrable fun nonroot ↦
      ∑' k,
        definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
          definition511Class target configurations root k nonroot :=
  (bridge.toIntegralTsumBoundary root).integrable_tsum

/-- The scalar series of shifted non-root term integrals is genuinely
summable. -/
theorem shiftedCollapsedTail_integral_summable
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    Summable fun k ↦
      ∫ nonroot,
        definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
          definition511Class target configurations root k nonroot ∂volume :=
  (bridge.toIntegralTsumBoundary root).summable_integral

/-- Exact non-root integral--series interchange for the shifted physical
collapsed tail. -/
theorem integral_shiftedCollapsedTail_eq_tsum_integral
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    (∫ nonroot,
        ∑' k,
          definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
            definition511Class target configurations root k nonroot ∂volume) =
      ∑' k,
        ∫ nonroot,
          definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
            definition511Class target configurations root k nonroot ∂volume :=
  (bridge.toIntegralTsumBoundary root).integral_tsum_eq_tsum_integral

/-- The physical post-`L1` pullback is genuinely integrable on the non-root
coordinates.  This is derived from the equation-(5.32) integrability field
and the nonzero epsilon root factor already proved in the post-`L1` module. -/
theorem physicalPostL1_nonroot_integrable
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    Integrable fun nonroot ↦
      definition538PhysicalRetainedNonrootSlice target.1
        (definition539PhysicalErrorRetainedPostL1Pullback data realBoundary
          i penrose target labels) root nonroot := by
  have postIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d target.1.1.data ↦
        penrose (definition539PhysicalErrorRetainedMolecule target)
          (definition539PostL1MoleculeDensity data realBoundary i
            (definition539PhysicalErrorRetainedMolecule target))
          (assembleMoleculeConfiguration labels (root, nonroot))) := by
    have exactIntegrable :=
      definition539_penrosePostL1_nonroot_integrable data boundary analytic
        compatibility realBoundary i penrose
        (definition539PhysicalErrorRetainedMolecule target) s
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError target))
        labels bridge.equation532_integrable root
    exact exactIntegrable
  refine postIntegrable.congr ?_
  filter_upwards with nonroot
  unfold definition539PhysicalErrorRetainedPostL1Pullback
  exact
    (definition538PhysicalRetainedNormalizedPullback_nonrootSlice target.1
      labels _ root nonroot).symm

/-- Consequently the original physical collapsed-tail pullback, not merely
its shifted series presentation, has a genuine non-root integral. -/
theorem collapsedTailPullback_nonroot_integrable
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target labels)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    Integrable fun nonroot ↦
      definition538PhysicalRetainedNonrootSlice target.1
        (definition539PhysicalErrorCollapsedTailPullback data i penrose
          definition511Class target configurations) root nonroot := by
  refine (bridge.physicalPostL1_nonroot_integrable compatibility root).congr ?_
  filter_upwards with nonroot
  exact (bridge.collapsedTailPullback_eq_physicalPostL1
    penroseContinuity
    (definition538PhysicalRetainedAssembleRootNonrootConfiguration
      target.1 (root, nonroot))).symm

/-! ## The fixed-class integrated equation-(5.39) bridge -/

/-- The original fixed-class physical collapsed tail, integrated over the
non-root coordinates of the matched representative and multiplied by the
exact root scaling, is the signed equation-(5.32) term. -/
theorem
    rootRescaling_mul_integral_collapsedTailPullback_eq_equation532SignedTerm
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target labels)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          definition538PhysicalRetainedNonrootSlice target.1
            (definition539PhysicalErrorCollapsedTailPullback data i penrose
              definition511Class target configurations) root nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels bridge.equation532_integrable root := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          definition538PhysicalRetainedNonrootSlice target.1
            (definition539PhysicalErrorCollapsedTailPullback data i penrose
              definition511Class target configurations) root nonroot ∂volume =
      parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          definition538PhysicalRetainedNonrootSlice target.1
            (definition539PhysicalErrorRetainedPostL1Pullback data
              realBoundary i penrose target labels) root nonroot ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards with nonroot
        exact bridge.collapsedTailPullback_eq_physicalPostL1 penroseContinuity
          (definition538PhysicalRetainedAssembleRootNonrootConfiguration
            target.1 (root, nonroot))
    _ = definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels bridge.equation532_integrable root :=
      definition539_rootRescaling_mul_physicalErrorPostL1Integral_eq_equation532SignedTerm
        data boundary analytic compatibility realBoundary i penrose target
          labels bridge.equation532_integrable root

/-- The same fixed-class identity with the shifted tail displayed inside the
non-root integral.  Its integrability is guaranteed by the explicit
integrated norm majorant. -/
theorem
    rootRescaling_mul_integral_shiftedCollapsedTail_eq_equation532SignedTerm
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target labels)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          ∑' k,
            definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
              definition511Class target configurations root k nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels bridge.equation532_integrable root := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          ∑' k,
            definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
              definition511Class target configurations root k nonroot ∂volume =
      parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
          definition538PhysicalRetainedNonrootSlice target.1
            (definition539PhysicalErrorCollapsedTailPullback data i penrose
              definition511Class target configurations) root nonroot ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards with nonroot
        exact (bridge.collapsedTailNonrootSlice_eq_shifted root nonroot).symm
    _ = definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels bridge.equation532_integrable root :=
      bridge.rootRescaling_mul_integral_collapsedTailPullback_eq_equation532SignedTerm
        compatibility penroseContinuity root

/-- Strongest fixed-class statement: after the justified non-root
integral--`tsum` interchange, the root-rescaled genuine series of shifted
physical term integrals is exactly the signed equation-(5.32) associated
integral. -/
theorem
    rootRescaling_mul_tsum_integral_shiftedCollapsedTail_eq_equation532SignedTerm
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      boundary analytic realBoundary i definition511Class penrose target
      labels configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target labels)
    (root : MoleculeRootConfiguration d target.1.1.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k,
          ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
            definition539PhysicalErrorShiftedCollapsedNonrootTerm data i penrose
              definition511Class target configurations root k nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels bridge.equation532_integrable root := by
  rw [← bridge.integral_shiftedCollapsedTail_eq_tsum_integral root]
  exact bridge.rootRescaling_mul_integral_shiftedCollapsedTail_eq_equation532SignedTerm
    compatibility penroseContinuity root

end Definition539PhysicalErrorIntegratedBridgeBoundary

end

end Boltzmann.HardSphere
