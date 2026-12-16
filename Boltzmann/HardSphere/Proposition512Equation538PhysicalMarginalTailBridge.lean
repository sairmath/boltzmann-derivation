module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalErrorIntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailIndex
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPostL1
public import Boltzmann.HardSphere.Remark513Equation515ChartConjugation

/-!
# Physical retained marginals and the shifted tail boundary in equation (5.38)

After the strict discarded-complement fiber has been summed and its
complementary flow has been removed by the `L1` identity, the surviving
quantity inside the retained Penrose factor is the marginal of the
preceding-layer signed sector density over the literal coordinates
`[N] \ p(M)`.  This file names that quotient-level marginal and rewrites the
existing fixed-fiber collapse with it definitionally.  The retained Penrose
operator is then applied explicitly; it is never dropped from the complete
fixed-ambient term.

For a fixed Definition-5.11 class, the file sums the concrete
Penrose-applied marginals over the honest residual placement fibers and the
admissible physical tail subsets.  Every residual evaluation supplies a raw
representative, a proof that it represents the indexed strict class, a
normalized chart, and a retained configuration.  The exact dependent tail
equivalence changes the ambient index from `n` to `|M|_p - s + k`.  All slice
integrability, residual countability, residual summability, and
ambient-series summability assumptions remain explicit.

The final regular and exact-error theorems consume only a termwise physical
identification after those analytic boundaries.  They identify every
shifted fixed-ambient coupled term with a physical retained pullback of the
corresponding post-`L1` Penrose summand.  They consequently prove a series
equality rather than assuming one.

The termwise identification is intentionally not constructed here.  It must
combine the retained Penrose operator, physical coordinate covariance, the
finite subset normalization, and the multiplicity-sensitive residual orbit.
Nor does this file commute an algebraic Penrose operator with an infinite
`tsum`; the pullback result therefore stops at the genuine series of
termwise pullbacks, before the full pullback from equation (5.39).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## The quotient-level retained marginal -/

/-- The exact marginal which remains after removing the complementary flow
for one strict retained quotient class.  Its argument consists precisely of
the retained coordinates `p(M)`; the integral is over `[N] \ p(M)` on the
literal one-based physical carrier. -/
def definition538PhysicalRetainedPreviousSignedSectorMarginal
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters57) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained) → ℝ :=
  fun retainedConfiguration ↦
    ∫ selected : Definition51PartialConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained),
      definition536PreviousSignedSectorDensity data i N
        (definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained)
          selected retainedConfiguration) ∂volume

/-- The regular fixed-fiber collapse has exactly the quotient-level retained
marginal as its right-hand side. -/
theorem
    definition538_physicalRegularComplementFiber_tsumIntegral_eq_retainedMarginal
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau
      (parameters48.Lambda (definition48PositiveLayerOfFin i))
      parameters48.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau)
      (definition536PreviousSignedSectorDensity data i N))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (sliceIntegrable : Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset retained.1)
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration))
    (integralBoundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration)
    (flowBoundary : Definition538PhysicalRegularComplementFiberFlowBoundary
      truncated pairOperators retained
        (definition536PreviousSignedSectorDensity data i N) fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained (definition536PreviousSignedSectorDensity data i N)
          retainedConfiguration fiber selected ∂volume) =
      definition538PhysicalRetainedPreviousSignedSectorMarginal data i
        retained.1 retainedConfiguration := by
  exact
    definition538_physicalRegularComplementFiber_previousSignedSector_tsumIntegral
      data i truncated compatibility pairOperators retained fullSummable
      retainedConfiguration sliceIntegrable integralBoundary flowBoundary

/-- The signed exact-error fixed-fiber collapse has the same literal retained
marginal.  No unsigned error majorant occurs in this identity. -/
theorem
    definition538_physicalErrorComplementFiber_tsumIntegral_eq_retainedMarginal
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau
      (parameters48.Lambda (definition48PositiveLayerOfFin i))
      parameters48.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau)
      (definition536PreviousSignedSectorDensity data i N))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (sliceIntegrable : Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset retained.1)
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration))
    (integralBoundary :
      Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
        pairOperators retained
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration)
    (flowBoundary : Definition538PhysicalErrorComplementFiberFlowBoundary
      truncated pairOperators retained
        (definition536PreviousSignedSectorDensity data i N) fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained (definition536PreviousSignedSectorDensity data i N)
          retainedConfiguration fiber selected ∂volume) =
      definition538PhysicalRetainedPreviousSignedSectorMarginal data i
        retained.1 retainedConfiguration := by
  exact
    definition538_physicalErrorComplementFiber_previousSignedSector_tsumIntegral
      data i truncated compatibility pairOperators retained fullSummable
      retainedConfiguration sliceIntegrable integralBoundary flowBoundary

/-! ## Applying the retained Penrose operator to the marginal -/

/-- Write a density on literal retained physical coordinates as a density on
the normalized finite molecule carrier.  This is the inverse coordinate
change to `definition538PhysicalRetainedNormalizedPullback`. -/
def definition538PhysicalRetainedNormalizedPushforward
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (density : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ) :
    Boltzmann.Configuration d retained.1.data.incidence.lineCount → ℝ :=
  fun configuration ↦
    density
      ((definition538PhysicalRetainedLineConfigurationMeasurableEquiv
          d retained).symm
        ((finiteLabelConfigurationEquiv labels).symm configuration))

/-- Pulling the normalized pushforward back to physical retained coordinates
recovers the original density exactly. -/
@[simp]
theorem definition538PhysicalRetainedNormalizedPullback_pushforward
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (density : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained)) → ℝ)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained))) :
    definition538PhysicalRetainedNormalizedPullback retained labels
        (definition538PhysicalRetainedNormalizedPushforward retained labels
          density) configuration =
      density configuration := by
  simp [definition538PhysicalRetainedNormalizedPullback,
    definition538PhysicalRetainedNormalizedPushforward,
    definition538PhysicalRetainedNormalizedConfiguration]

/-- Pushing a normalized pullback forward also recovers the original finite
coordinate density.  Thus the two named coordinate operations have exactly
opposite orientations. -/
@[simp]
theorem definition538PhysicalRetainedNormalizedPushforward_pullback
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (labels : NormalizedLineLabeling retained.1.data.incidence)
    (density : Boltzmann.Configuration d
      retained.1.data.incidence.lineCount → ℝ)
    (configuration : Boltzmann.Configuration d
      retained.1.data.incidence.lineCount) :
    definition538PhysicalRetainedNormalizedPushforward retained labels
        (definition538PhysicalRetainedNormalizedPullback retained labels
          density) configuration =
      density configuration := by
  simp [definition538PhysicalRetainedNormalizedPullback,
    definition538PhysicalRetainedNormalizedPushforward,
    definition538PhysicalRetainedNormalizedConfiguration]

/-- The actual regular retained factor in equation (5.38): conjugate the
carrier-exact Penrose operator into the selected normalized chart, apply it
to the normalized form of the quotient-level retained marginal, then pull
the output back to physical retained coordinates. -/
def definition538PhysicalRegularRetainedPenroseMarginal
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalRegularRetainedToExactF
    retained
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (definition57ChartedPenroseOperator penrose molecule labels
      (definition538PhysicalRetainedNormalizedPushforward retained.1 labels
        (definition538PhysicalRetainedPreviousSignedSectorMarginal data i
          (definition510Equation517PhysicalRetainedClass retained.1))))

/-- The signed exact-error retained Penrose factor.  This is the auxiliary
signed recurrence branch, not the unsigned upper error operator. -/
def definition538PhysicalErrorRetainedPenroseMarginal
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalErrorRetainedToExactFError
    retained
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule
      (definition538PhysicalRetainedNormalizedPushforward retained.1 labels
        (definition538PhysicalRetainedPreviousSignedSectorMarginal data i
          (definition510Equation517PhysicalRetainedClass retained.1))))

/-! ## Regular physical fixed-ambient terms -/

/-- Concrete data needed to evaluate the retained Penrose factor at one
regular residual placement.  The equality field prevents a representative
of an unrelated strict retained class from being inserted. -/
structure Definition538PhysicalRegularPlacementEvaluation
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (i : Fin parameters48.L)
    {definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s}
    (indexed :
      Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber indexed.2)
    where
  retained : Definition510Equation517PhysicalRegularRetainedRepresentative
    (s + indexed.1) (i.1 + 1) s
      (parameters48.definition57ParametersAt i)
  retained_class :
    (⟨definition510Equation517PhysicalRetainedClass retained.1,
        retained.2⟩ : Definition510Equation517PhysicalRegularRetainedClass
          (s + indexed.1) (i.1 + 1) s
            (parameters48.definition57ParametersAt i)) =
      placement.1.1
  labels : NormalizedLineLabeling retained.1.1.data.incidence
  configuration : Definition51ComplementConfiguration d
    (definition538PhysicalRetainedComplementParticleSubset
      (definition510Equation517PhysicalRetainedClass retained.1))

/-- A concrete regular retained evaluation on every honest tail-subset and
residual-placement index.  No canonical representative choice is asserted. -/
abbrev Definition538PhysicalRegularRetainedConfigurationFamily
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (i : Fin parameters48.L)
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s) :=
  ∀ indexed :
      Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class,
    ∀ placement : Definition537PhysicalRegularTailPlacementFiber indexed.2,
      Definition538PhysicalRegularPlacementEvaluation
        (d := d) i indexed placement

/-- The collapsed regular contribution at one ambient tail size and one
admissible retained subset.  It retains the genuine residual-placement
`tsum` and the original ambient `1 / n!` coefficient. -/
def definition538PhysicalRegularCollapsedAmbientSubsetTerm
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalRegularAmbientTailSubsetIndex
      definition511Class) : ℝ :=
  definition48InverseFactorialReal indexed.1 *
    ∑' placement : Definition537PhysicalRegularTailPlacementFiber indexed.2,
      let evaluation := configurations indexed placement
      definition538PhysicalRegularRetainedPenroseMarginal data i penrose
        evaluation.retained evaluation.labels evaluation.configuration

/-- The complete regular collapsed contribution at one original ambient tail
size `n`, before the lower-bound shift. -/
def definition538PhysicalRegularCollapsedFixedAmbientTerm
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (n : ℕ) : ℝ :=
  ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class,
    definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
      definition511Class configurations ⟨n, subset⟩

/-- Explicit analytic hypotheses which make the regular coupled
Penrose-marginal series genuine at every index used below. -/
structure Definition538PhysicalRegularCollapsedTailBoundary
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class) : Prop where
  /-- Every displayed complementary-coordinate marginal is a genuine
  Bochner integral. -/
  slice_integrable : ∀
      (indexed :
        Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class)
      (placement :
        Definition537PhysicalRegularTailPlacementFiber indexed.2)
      (retainedConfiguration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass
            (configurations indexed placement).retained.1))),
    let evaluation := configurations indexed placement
    Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass
            evaluation.retained.1))
        (definition536PreviousSignedSectorDensity data i (s + indexed.1))
        retainedConfiguration)
  /-- Every residual placement fiber used by the physical series is
  countable. -/
  placement_countable : ∀ indexed :
      Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class,
    Countable (Definition537PhysicalRegularTailPlacementFiber indexed.2)
  /-- The signed residual series of Penrose-applied marginals converges at
  every ambient/subset index. -/
  placement_summable : ∀ indexed :
      Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class,
    Summable fun placement :
        Definition537PhysicalRegularTailPlacementFiber indexed.2 ↦
      let evaluation := configurations indexed placement
      definition538PhysicalRegularRetainedPenroseMarginal data i penrose
        evaluation.retained evaluation.labels evaluation.configuration
  /-- The complete ambient/subset family, after the residual sum, is
  summable. -/
  ambient_subset_summable : Summable
    (definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
      definition511Class configurations)

namespace Definition538PhysicalRegularCollapsedTailBoundary

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
    (d := d) i definition511Class}

/-- Summability of the original fixed-ambient regular series follows from
the flattened dependent family. -/
theorem fixedAmbient_summable
    (boundary : Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    Summable fun n ↦
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n := by
  simpa only [definition538PhysicalRegularCollapsedFixedAmbientTerm] using
    boundary.ambient_subset_summable.sigma

/-- The exact physical lower-bound shift for the regular collapsed series. -/
theorem tsum_fixedAmbient_eq_shifted
    (boundary : Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    (∑' n,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑' k,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FParticleCount definition511Class - s +
            k) := by
  calc
    (∑' n,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations n) =
        ∑' indexed :
            Definition538PhysicalRegularAmbientTailSubsetIndex
              definition511Class,
          definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
            definition511Class configurations indexed := by
      simpa only [definition538PhysicalRegularCollapsedFixedAmbientTerm] using
        boundary.ambient_subset_summable.tsum_sigma.symm
    _ = ∑' k,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
              (definition537Definition511FParticleCount definition511Class -
                s + k) definition511Class,
            definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
              definition511Class configurations
              ⟨definition537Definition511FParticleCount definition511Class -
                  s + k, subset⟩ :=
      definition538_tsum_regularAmbientTailSubsets_eq_shifted
        definition511Class
        (fun n subset ↦
          definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
            definition511Class configurations ⟨n, subset⟩)
        boundary.ambient_subset_summable
    _ = ∑' k,
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FParticleCount definition511Class - s +
            k) := by
      rfl

/-- The shifted regular fixed-ambient family is summable, not merely assigned
a fallback `tsum` value. -/
theorem shiftedFixedAmbient_summable
    (boundary : Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    Summable fun k ↦
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s +
          k) := by
  have shifted : Summable
      ((fun n ↦
        definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations n) ∘
        (fun k ↦
          definition537Definition511FParticleCount definition511Class - s +
            k)) :=
    boundary.fixedAmbient_summable.comp_injective (by
      intro first second equal
      exact Nat.add_left_cancel equal)
  simpa only [Function.comp_def] using shifted

end Definition538PhysicalRegularCollapsedTailBoundary

/-! ## Termwise regular post-L1 targets -/

/-- The `k`-th signed post-`L1` density summand, after applying the retained
regular Penrose operator and pulling it back to literal physical retained
coordinates. -/
def definition538PhysicalRegularRetainedPostL1SummandPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (_realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      retained.1.1.data.incidence)
    (k : ℕ) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalRegularRetainedToExactF
    retained
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule (fun configuration ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k))

/-- The strongest direct physical-pullback conclusion available without an
unproved infinite-series continuity property for the retained Penrose
operator.  The target `tsum` is genuine by the preceding analytic boundary
and the termwise identification. -/
theorem definition538_regularCollapsedTailSeries_eq_postL1SummandPullbacks
    {d s Ntarget : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (boundary : Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations)
    (target : Definition510Equation517PhysicalRegularRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (termwise : ∀ k,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FParticleCount definition511Class - s +
            k) =
        definition538PhysicalRegularRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration) :
    (∑' n,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑' k,
        definition538PhysicalRegularRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration := by
  rw [boundary.tsum_fixedAmbient_eq_shifted]
  exact tsum_congr termwise

/-- The regular termwise physical pullback series in the preceding theorem
is summable. -/
theorem definition538_regularPostL1SummandPullbacks_summable
    {d s Ntarget : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (boundary : Definition538PhysicalRegularCollapsedTailBoundary data i penrose
      definition511Class configurations)
    (target : Definition510Equation517PhysicalRegularRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (termwise : ∀ k,
      definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FParticleCount definition511Class - s +
            k) =
        definition538PhysicalRegularRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration) :
    Summable fun k ↦
      definition538PhysicalRegularRetainedPostL1SummandPullback data
        realBoundary i
        penrose target labels k targetConfiguration :=
  boundary.shiftedFixedAmbient_summable.congr termwise

/-! ## Exact-error physical fixed-ambient terms -/

/-- Concrete evaluation data for one signed exact-error residual placement. -/
structure Definition538PhysicalErrorPlacementEvaluation
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (i : Fin parameters48.L)
    {definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s}
    (indexed :
      Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber indexed.2)
    where
  retained : Definition510Equation517PhysicalErrorRetainedRepresentative
    (s + indexed.1) (i.1 + 1) s
      (parameters48.definition57ParametersAt i)
  retained_class :
    (⟨definition510Equation517PhysicalRetainedClass retained.1,
        retained.2⟩ : Definition510Equation517PhysicalErrorRetainedClass
          (s + indexed.1) (i.1 + 1) s
            (parameters48.definition57ParametersAt i)) =
      placement.1.1
  labels : NormalizedLineLabeling retained.1.1.data.incidence
  configuration : Definition51ComplementConfiguration d
    (definition538PhysicalRetainedComplementParticleSubset
      (definition510Equation517PhysicalRetainedClass retained.1))

/-- Concrete signed exact-error evaluations on every tail-subset and
residual-placement index.  No canonical representative is selected. -/
abbrev Definition538PhysicalErrorRetainedConfigurationFamily
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (i : Fin parameters48.L)
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s) :=
  ∀ indexed :
      Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class,
    ∀ placement : Definition537PhysicalErrorTailPlacementFiber indexed.2,
      Definition538PhysicalErrorPlacementEvaluation
        (d := d) i indexed placement

/-- The signed exact-error collapsed contribution at one ambient tail size
and one admissible retained subset.  Norms and the unsigned upper error term
do not appear. -/
def definition538PhysicalErrorCollapsedAmbientSubsetTerm
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalErrorAmbientTailSubsetIndex
      definition511Class) : ℝ :=
  definition48InverseFactorialReal indexed.1 *
    ∑' placement : Definition537PhysicalErrorTailPlacementFiber indexed.2,
      let evaluation := configurations indexed placement
      definition538PhysicalErrorRetainedPenroseMarginal data i penrose
        evaluation.retained evaluation.labels evaluation.configuration

/-- The complete signed exact-error contribution at one original ambient
tail size. -/
def definition538PhysicalErrorCollapsedFixedAmbientTerm
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (n : ℕ) : ℝ :=
  ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class,
    definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
      definition511Class configurations ⟨n, subset⟩

/-- Explicit analytic hypotheses for the signed exact-error collapsed tail
series.  These certify convergence only; they do not turn the signed branch
into the unsigned error majorant. -/
structure Definition538PhysicalErrorCollapsedTailBoundary
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class) : Prop where
  /-- Every signed marginal is represented by an integrable slice. -/
  slice_integrable : ∀
      (indexed :
        Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class)
      (placement : Definition537PhysicalErrorTailPlacementFiber indexed.2)
      (retainedConfiguration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass
            (configurations indexed placement).retained.1))),
    let evaluation := configurations indexed placement
    Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset
          (definition510Equation517PhysicalRetainedClass
            evaluation.retained.1))
        (definition536PreviousSignedSectorDensity data i (s + indexed.1))
        retainedConfiguration)
  /-- Every exact-error residual placement fiber is countable. -/
  placement_countable : ∀ indexed :
      Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class,
    Countable (Definition537PhysicalErrorTailPlacementFiber indexed.2)
  /-- The signed exact-error residual series converges at every index. -/
  placement_summable : ∀ indexed :
      Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class,
    Summable fun placement :
        Definition537PhysicalErrorTailPlacementFiber indexed.2 ↦
      let evaluation := configurations indexed placement
      definition538PhysicalErrorRetainedPenroseMarginal data i penrose
        evaluation.retained evaluation.labels evaluation.configuration
  /-- The complete exact-error ambient/subset family is summable. -/
  ambient_subset_summable : Summable
    (definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
      definition511Class configurations)

namespace Definition538PhysicalErrorCollapsedTailBoundary

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511FError
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
    (d := d) i definition511Class}

/-- Summability of the original exact-error fixed-ambient series. -/
theorem fixedAmbient_summable
    (boundary : Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    Summable fun n ↦
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n := by
  simpa only [definition538PhysicalErrorCollapsedFixedAmbientTerm] using
    boundary.ambient_subset_summable.sigma

/-- The exact lower-bound shift on the signed exact-error physical series. -/
theorem tsum_fixedAmbient_eq_shifted
    (boundary : Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    (∑' n,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑' k,
        definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FErrorParticleCount definition511Class -
            s + k) := by
  calc
    (∑' n,
        definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations n) =
        ∑' indexed : Definition538PhysicalErrorAmbientTailSubsetIndex
            definition511Class,
          definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
            definition511Class configurations indexed := by
      simpa only [definition538PhysicalErrorCollapsedFixedAmbientTerm] using
        boundary.ambient_subset_summable.tsum_sigma.symm
    _ = ∑' k,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k) definition511Class,
            definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
              definition511Class configurations
              ⟨definition537Definition511FErrorParticleCount
                  definition511Class - s + k, subset⟩ :=
      definition538_tsum_errorAmbientTailSubsets_eq_shifted
        definition511Class
        (fun n subset ↦
          definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
            definition511Class configurations ⟨n, subset⟩)
        boundary.ambient_subset_summable
    _ = ∑' k,
        definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FErrorParticleCount definition511Class -
            s + k) := by
      rfl

/-- The shifted exact-error fixed-ambient family is genuinely summable. -/
theorem shiftedFixedAmbient_summable
    (boundary : Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations) :
    Summable fun k ↦
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class -
          s + k) := by
  have shifted : Summable
      ((fun n ↦
        definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations n) ∘
        (fun k ↦
          definition537Definition511FErrorParticleCount definition511Class -
            s + k)) :=
    boundary.fixedAmbient_summable.comp_injective (by
      intro first second equal
      exact Nat.add_left_cancel equal)
  simpa only [Function.comp_def] using shifted

end Definition538PhysicalErrorCollapsedTailBoundary

/-! ## Termwise exact-error post-L1 targets -/

/-- The `k`-th signed post-`L1` density summand after the exact-error retained
Penrose operator and physical-coordinate pullback.  This remains a signed
auxiliary recurrence term, not the paper's unsigned upper error term. -/
def definition538PhysicalErrorRetainedPostL1SummandPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (_realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      retained.1.1.data.incidence)
    (k : ℕ) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalErrorRetainedToExactFError
    retained
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule (fun configuration ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k))

/-- The direct signed exact-error bridge to the genuine series of physical
post-`L1` summand pullbacks. -/
theorem definition538_errorCollapsedTailSeries_eq_postL1SummandPullbacks
    {d s Ntarget : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (boundary : Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (termwise : ∀ k,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FErrorParticleCount definition511Class -
            s + k) =
        definition538PhysicalErrorRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration) :
    (∑' n,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n) =
      ∑' k,
        definition538PhysicalErrorRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration := by
  rw [boundary.tsum_fixedAmbient_eq_shifted]
  exact tsum_congr termwise

/-- The signed exact-error pullback summand series is summable under the
physical analytic boundary and the termwise identification. -/
theorem definition538_errorPostL1SummandPullbacks_summable
    {d s Ntarget : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (boundary : Definition538PhysicalErrorCollapsedTailBoundary data i penrose
      definition511Class configurations)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : Boltzmann.Molecule.NormalizedLineLabeling
      target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (termwise : ∀ k,
      definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
          definition511Class configurations
          (definition537Definition511FErrorParticleCount definition511Class -
            s + k) =
        definition538PhysicalErrorRetainedPostL1SummandPullback data
          realBoundary i
          penrose target labels k targetConfiguration) :
    Summable fun k ↦
      definition538PhysicalErrorRetainedPostL1SummandPullback data
        realBoundary i
        penrose target labels k targetConfiguration :=
  boundary.shiftedFixedAmbient_summable.congr termwise

end

end Boltzmann.HardSphere
