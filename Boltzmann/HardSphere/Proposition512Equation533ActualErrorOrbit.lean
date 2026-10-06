module

public import Boltzmann.HardSphere.Remark513Equation534UpperDefinition511
public import Boltzmann.HardSphere.ExactPenroseEquation517Series

/-!
# The post-reindexing actual-error orbit in Proposition 5.12

After the grand-canonical expansion in the proof of Proposition 5.12 has
been reindexed and the complementary variables have been integrated out,
the actual error produced by the equation-(5.17) `O1` operators is indexed by
the same normalized error-representative orbit that appears in Remark 5.13.
This file isolates the analytic algebra at that final stage.

This file constructs such an integrated orbit from a minimal family of
post-L1 actual outputs on the same finite configuration carriers as the
concrete unsigned associated-transport realizations.  The construction keeps
three analytic inputs explicit: pointwise domination by the unsigned output
on the absolute preceding-layer density, integrability of the actual
non-root integrand, and positivity of epsilon.  It uses exactly the stored
realization chart, paper-root conversion, associated-integral epsilon factor,
and Remark-5.13 factorial normalization used by the upper orbit.

An optional stronger interface supplies linear actual operators satisfying
Definition-1.6 `O1` and proves that applying them to the literal density at
the equation-(5.32) time produces the required post-L1 domination.  That
operator family is still supplied data.  In particular, this file does not
construct it from the equation-(5.17) `retainedActualErrorOperator` or prove
the dimension-reducing tail/complement integration, carrier conjugacy,
grand-canonical reindexing, Fubini theorem, or epsilon cancellation needed
for that provenance.  It does not identify the actual orbit with the signed
Penrose term on `Definition511FError`, and it does not define or prove the
recurrence in equation (5.33).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Supplied actual-error orbit and its domination boundary -/

/-- The function carrier supplied for the putative actual equation-(5.17)
error contribution after every integration, grand-canonical reindexing, and
Remark-5.13 normalization needed after equation (5.39).

The first argument is the remaining paper root configuration and the second
is the exact dependent error-orbit index.  The type itself records none of
the analytic provenance asserted by the interpretation above.  This is
supplied data, not a signed equation-(5.32) error-class term. -/
abbrev Definition512Equation533IntegratedActualErrorOrbit
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ) :=
  PaperConfiguration d s →
    Definition511FErrorRemark513OrbitIndex parameters ell s → ℝ

/-- Orbitwise domination of the integrated actual equation-(5.17) error by
the factorial-weighted upper equation-(5.32) orbit.

Establishing this predicate from the concrete retained `O1` operators still
requires the missing grand-canonical label reindexing, complement-flow
integral preservation, Fubini theorem, and epsilon cancellation. -/
def Definition512Equation533ActualErrorOrbitDomination
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s) : Prop :=
  ∀ (z : PaperConfiguration d s)
      (index : Definition511FErrorRemark513OrbitIndex parameters ell s),
    |actualOrbit z index| ≤
      definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z index

/-! ## Minimal post-L1 actual outputs -/

/-- A post-L1 actual output on every exact error representative.

The value has already applied the actual error operator to the literal
preceding-layer density.  Its carrier is exactly the normalized finite
configuration carrier used by the corresponding upper realization.  This
minimal interface does not assert how the output was obtained from the
equation-(5.17) retained operator. -/
abbrev Definition57ExactFErrorEquation533PostL1ActualOutputFamily
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ) :=
  (M : Definition57ExactFError parameters ell s) →
    Definition57Function
      (Boltzmann.Configuration d
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data.incidence.lineCount)

/-- Pointwise domination of a post-L1 actual output by the concrete unsigned
operator applied to the absolute value of the same preceding-layer density.

This is the minimal analytic boundary used by the associated integral below.
-/
def Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s) : Prop :=
  ∀ (M : Definition57ExactFError parameters ell s)
    (z : Boltzmann.Configuration d
      (definition57ExactFErrorToOneLayerMolecule
        parameters ell s M).molecule.data.incidence.lineCount),
    |actualOutput M z| ≤
      (realizations M).unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density
            (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
            tau zPrime|)
        z

/-- Integrability of every post-L1 actual output over the non-root phase
carrier after assembly in the normalized chart stored by the upper
realization. -/
def Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s) : Prop :=
  ∀ (M : Definition57ExactFError parameters ell s)
    (root : MoleculeRootConfiguration d
      (definition57ExactFErrorToOneLayerMolecule
        parameters ell s M).molecule.data),
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d
          (definition57ExactFErrorToOneLayerMolecule
            parameters ell s M).molecule.data ↦
        actualOutput M
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels (root, nonroot)))

/-! ## Optional construction from an `O1` linear-operator family -/

/-- One actual error linear operator for every exact error representative.

For each `M`, the operator acts on exactly the normalized finite
configuration carrier on which `(realizations M).unsignedOperator` acts.  No
field asserts that this operator is the conjugate of the equation-(5.17)
`retainedActualErrorOperator`; that provenance remains a separate obligation.
-/
abbrev Definition57ExactFErrorEquation533PostL1ActualOperatorFamily
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (_realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau) :=
  (M : Definition57ExactFError parameters ell s) →
    Definition57LinearOperator
      (Boltzmann.Configuration d
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data.incidence.lineCount)

/-- Definition-1.6 `O1` domination for every exact error representative.

This is the precise operator-level boundary that the future conjugacy from
the equation-(5.17) actual error operators must establish. -/
def Definition57ExactFErrorEquation533PostL1ActualOperatorO1Family
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOperators :
      Definition57ExactFErrorEquation533PostL1ActualOperatorFamily
      d ell parameters s realizations) : Prop :=
  ∀ M : Definition57ExactFError parameters ell s,
    Definition16OperatorO1
      (actualOperators M) (realizations M).unsignedOperator

/-- Apply an optional actual linear-operator family to the literal
preceding-layer density, producing a value in the minimal post-L1 output
interface. -/
def definition57ExactFErrorEquation533PostL1ActualOutputOfOperator
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOperators :
      Definition57ExactFErrorEquation533PostL1ActualOperatorFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d) :
    Definition57ExactFErrorEquation533PostL1ActualOutputFamily
      d ell parameters s :=
  fun M ↦ actualOperators M
    (definition57Equation532Input density
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M) tau)

/-- Definition-1.6 `O1` domination yields the minimal post-L1 pointwise
output domination required by the associated-integral construction. -/
theorem
    definition57ExactFErrorEquation533PostL1ActualOutputOfOperator_domination
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOperators :
      Definition57ExactFErrorEquation533PostL1ActualOperatorFamily
        d ell parameters s realizations)
    (operatorO1 :
      Definition57ExactFErrorEquation533PostL1ActualOperatorO1Family
        parameters s realizations actualOperators)
    (density : Definition57RealDensityEvolution d) :
    Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
      parameters s realizations density
      (definition57ExactFErrorEquation533PostL1ActualOutputOfOperator
        parameters s realizations actualOperators density) := by
  intro M z
  exact operatorO1 M
    (definition57Equation532Input density
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M) tau)
    z

/-- The explicit non-root integrability obligation for outputs constructed
from an optional actual linear-operator family. -/
abbrev Definition57ExactFErrorEquation533PostL1ActualOperatorIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOperators :
      Definition57ExactFErrorEquation533PostL1ActualOperatorFamily
        d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d) :=
  Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
    parameters s realizations
      (definition57ExactFErrorEquation533PostL1ActualOutputOfOperator
        parameters s realizations actualOperators density)

/-- The actual equation-(5.33) representative contribution after the
associated non-root integral, evaluated on the literal paper root carrier.

Its density time, stored chart, root conversion, and epsilon factor are
identical to those in the upper raw term.  The integrability witness is kept
in the interface even though Lean's integral is total. -/
noncomputable def definition57ExactFErrorEquation533PostL1ActualRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (_actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput) :
    Definition57ExactFError parameters ell s →
      PaperConfiguration d s → ℝ :=
  fun M z ↦
    associatedIntegralEpsilonFactor d
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s M).molecule.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d
          (definition57ExactFErrorToOneLayerMolecule
            parameters ell s M).molecule.data,
        actualOutput M
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels
            (remark513PaperConfigurationToMoleculeRoot M.1 s
              (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
                parameters ell s M) z,
              nonroot)) ∂volume

/-- The concrete actual associated-integral raw term is bounded by the upper
raw term on the same representative and paper-root configuration. -/
theorem
    definition57ExactFErrorEquation533PostL1ActualRawTerm_abs_le_upperRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (density : Definition57RealDensityEvolution d)
    (outputDomination :
      Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
        parameters s realizations density actualOutput)
    (actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    |definition57ExactFErrorEquation533PostL1ActualRawTerm parameters s
        realizations actualOutput actualIntegrableFamily M z| ≤
      definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density upperIntegrableFamily M z := by
  let molecule :=
    definition57ExactFErrorToOneLayerMolecule parameters ell s M
  let root : MoleculeRootConfiguration d molecule.molecule.data :=
    remark513PaperConfigurationToMoleculeRoot M.1 s
      (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
        parameters ell s M) z
  let actualIntegrand :
      MoleculeNonrootConfiguration d molecule.molecule.data → ℝ :=
    fun nonroot ↦
      actualOutput M
        (assembleMoleculeConfiguration
          (realizations M).flow.dynamics.labels (root, nonroot))
  let upperIntegrand :
      MoleculeNonrootConfiguration d molecule.molecule.data → ℝ :=
    fun nonroot ↦
      (realizations M).unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density
            (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
            tau zPrime|)
        (assembleMoleculeConfiguration
          (realizations M).flow.dynamics.labels (root, nonroot))
  have integralBound :
      |∫ nonroot : MoleculeNonrootConfiguration d molecule.molecule.data,
          actualIntegrand nonroot ∂volume| ≤
        ∫ nonroot : MoleculeNonrootConfiguration d molecule.molecule.data,
          upperIntegrand nonroot ∂volume := by
    have upperIntegrable : Integrable upperIntegrand := by
      simpa only [upperIntegrand] using upperIntegrableFamily M root
    have pointwiseBound : ∀ᵐ nonroot ∂volume,
        ‖actualIntegrand nonroot‖ ≤ upperIntegrand nonroot := by
      filter_upwards [] with nonroot
      simpa only [actualIntegrand, upperIntegrand, Real.norm_eq_abs] using
        outputDomination M
          (assembleMoleculeConfiguration
            (realizations M).flow.dynamics.labels (root, nonroot))
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le
        (f := actualIntegrand) upperIntegrable pointwiseBound)
  have factorPositive :
      0 < associatedIntegralEpsilonFactor d molecule.molecule.data epsilon :=
    associatedIntegralEpsilonFactor_pos hepsilon
  unfold definition57ExactFErrorEquation533PostL1ActualRawTerm
  unfold definition57ExactFErrorEquation532UpperRawTerm
  unfold definition57Equation532PaperUpperTerm
  unfold definition57Equation532UpperTerm
  change
    |associatedIntegralEpsilonFactor d molecule.molecule.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d molecule.molecule.data,
        actualIntegrand nonroot ∂volume| ≤
      associatedIntegralEpsilonFactor d molecule.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d molecule.molecule.data,
          upperIntegrand nonroot ∂volume
  rw [abs_mul, abs_of_pos factorPositive]
  exact mul_le_mul_of_nonneg_left integralBound factorPositive.le

/-! ## The concrete factorial-normalized actual orbit -/

/-- The actual associated-integral raw term placed on the flattened
Remark-5.13 error orbit with the exact equation-(5.34) factorial weight. -/
noncomputable def definition512Equation533PostL1ActualErrorOrbit
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput) :
    Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s :=
  fun z index ↦
    definition511FErrorRemark513OrbitTerm parameters ell s
      (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        (definition57ExactFErrorEquation533PostL1ActualRawTerm parameters s
          realizations actualOutput actualIntegrableFamily))
      z index

/-- Every concrete actual orbit summand is bounded by the corresponding
factorial-normalized upper orbit summand. -/
theorem
    definition512Equation533PostL1ActualErrorOrbit_abs_le_upperOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (density : Definition57RealDensityEvolution d)
    (outputDomination :
      Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
        parameters s realizations density actualOutput)
    (actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    |definition512Equation533PostL1ActualErrorOrbit parameters s
        realizations actualOutput actualIntegrableFamily z index| ≤
      definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z index := by
  let normalized :=
    definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1
  let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s normalized index.2
  have rawBound :=
    definition57ExactFErrorEquation533PostL1ActualRawTerm_abs_le_upperRawTerm
      parameters s realizations actualOutput density outputDomination
      actualIntegrableFamily upperIntegrableFamily hepsilon relabeled z
  have denominatorPositive :
      0 < (Nat.factorial
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ) := by
    positivity
  unfold definition512Equation533PostL1ActualErrorOrbit
  unfold definition511FErrorEquation532UpperOrbitTerm
  unfold definition511FErrorRemark513OrbitTerm
  change
    |definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        (definition57ExactFErrorEquation533PostL1ActualRawTerm parameters s
          realizations actualOutput actualIntegrableFamily)
        relabeled.1 z /
      (Nat.factorial
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ)| ≤
      definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        (definition57ExactFErrorEquation532UpperRawTerm parameters s
          realizations density upperIntegrableFamily)
        relabeled.1 z /
      (Nat.factorial
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ)
  rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe,
    definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe,
    abs_div, abs_of_pos denominatorPositive]
  exact div_le_div_of_nonneg_right rawBound denominatorPositive.le

/-- The concrete factorial-normalized orbit supplies the generic actual-orbit
domination boundary used by the equation-(5.33) API. -/
theorem definition512Equation533PostL1ActualErrorOrbit_domination
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (density : Definition57RealDensityEvolution d)
    (outputDomination :
      Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
        parameters s realizations density actualOutput)
    (actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon) :
    Definition512Equation533ActualErrorOrbitDomination parameters s
      realizations density upperIntegrableFamily
      (definition512Equation533PostL1ActualErrorOrbit parameters s
        realizations actualOutput actualIntegrableFamily) := by
  intro z index
  exact
    definition512Equation533PostL1ActualErrorOrbit_abs_le_upperOrbitTerm
      parameters s realizations actualOutput density outputDomination
      actualIntegrableFamily upperIntegrableFamily hepsilon z index

/-! ## Genuine summability and the actual-error sum -/

/-- Pointwise summability of the supplied integrated actual-error orbit. -/
def Definition512Equation533ActualErrorOrbitSummable
    {d ell : ℕ} {parameters : Definition57Parameters} {s : ℕ}
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (z : PaperConfiguration d s) : Prop :=
  Summable (actualOrbit z)

/-- Summability of the upper orbit implies summability of the actual-error
orbit by direct norm domination. -/
theorem Definition512Equation533ActualErrorOrbitSummable.of_upperOrbit
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (domination : Definition512Equation533ActualErrorOrbitDomination
      parameters s realizations density upperIntegrableFamily actualOrbit)
    (z : PaperConfiguration d s)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z)) :
    Definition512Equation533ActualErrorOrbitSummable actualOrbit z := by
  apply upperOrbitSummable.of_norm_bounded
  intro index
  simpa only [Real.norm_eq_abs] using domination z index

/-- Upper-orbit summability implies summability of the concrete post-L1
actual orbit. -/
theorem Definition512Equation533ActualErrorOrbitSummable.of_postL1Actual
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (actualOutput :
      Definition57ExactFErrorEquation533PostL1ActualOutputFamily
        d ell parameters s)
    (density : Definition57RealDensityEvolution d)
    (outputDomination :
      Definition57ExactFErrorEquation533PostL1ActualOutputDominationFamily
        parameters s realizations density actualOutput)
    (actualIntegrableFamily :
      Definition57ExactFErrorEquation533PostL1ActualIntegrableFamily
        parameters s realizations actualOutput)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z)) :
    Definition512Equation533ActualErrorOrbitSummable
      (definition512Equation533PostL1ActualErrorOrbit parameters s
        realizations actualOutput actualIntegrableFamily) z := by
  exact Definition512Equation533ActualErrorOrbitSummable.of_upperOrbit
    parameters s realizations density upperIntegrableFamily
    (definition512Equation533PostL1ActualErrorOrbit parameters s
      realizations actualOutput actualIntegrableFamily)
    (definition512Equation533PostL1ActualErrorOrbit_domination parameters s
      realizations actualOutput density outputDomination actualIntegrableFamily
      upperIntegrableFamily hepsilon)
    z upperOrbitSummable

/-- The genuine sum of the integrated actual-error orbit, defined only with
an explicit pointwise summability witness. -/
noncomputable def definition512Equation533ActualErrorOrbitSum
    {d ell : ℕ} {parameters : Definition57Parameters} {s : ℕ}
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (z : PaperConfiguration d s)
    (_summable : Definition512Equation533ActualErrorOrbitSummable
      actualOrbit z) : ℝ :=
  ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
    actualOrbit z index

@[simp]
theorem definition512Equation533ActualErrorOrbitSum_eq
    {d ell : ℕ} {parameters : Definition57Parameters} {s : ℕ}
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (z : PaperConfiguration d s)
    (summable : Definition512Equation533ActualErrorOrbitSummable
      actualOrbit z) :
    definition512Equation533ActualErrorOrbitSum actualOrbit z summable =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        actualOrbit z index :=
  rfl

/-! ## Comparison with the upper orbit and direct class sum -/

/-- The absolute value of the genuinely summable actual-error orbit is
bounded by the upper orbit `tsum`. -/
theorem definition512Equation533ActualErrorOrbitSum_abs_le_upperOrbitTsum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (domination : Definition512Equation533ActualErrorOrbitDomination
      parameters s realizations density upperIntegrableFamily actualOrbit)
    (z : PaperConfiguration d s)
    (actualOrbitSummable :
      Definition512Equation533ActualErrorOrbitSummable actualOrbit z)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z)) :
    |definition512Equation533ActualErrorOrbitSum actualOrbit z
        actualOrbitSummable| ≤
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532UpperOrbitTerm parameters s
          realizations density upperIntegrableFamily z index := by
  unfold definition512Equation533ActualErrorOrbitSum
  simpa only [Real.norm_eq_abs] using
    actualOrbitSummable.hasSum.norm_le_of_bounded upperOrbitSummable.hasSum
      (fun index ↦ by
        simpa only [Real.norm_eq_abs] using domination z index)

/-- Rewriting the preceding estimate with equation (5.34) gives the direct
Definition-5.11 upper class `tsum`.  This is still only the post-reindexing
actual-error estimate, not the recurrence or residual identity in equation
(5.33). -/
theorem definition512Equation533ActualErrorOrbitSum_abs_le_upperClassTsum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (domination : Definition512Equation533ActualErrorOrbitDomination
      parameters s realizations density upperIntegrableFamily actualOrbit)
    (z : PaperConfiguration d s)
    (actualOrbitSummable :
      Definition512Equation533ActualErrorOrbitSummable actualOrbit z)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z)) :
    |definition512Equation533ActualErrorOrbitSum actualOrbit z
        actualOrbitSummable| ≤
      ∑' moleculeClass : Definition511FError parameters ell s,
        definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant upperIntegrableFamily
          moleculeClass z := by
  rw [definition511FErrorEquation532UpperTerm_equation534_orbitSum
    parameters s realizations naturality density densityInvariant
      upperIntegrableFamily z upperOrbitSummable]
  exact definition512Equation533ActualErrorOrbitSum_abs_le_upperOrbitTsum
    parameters s realizations density upperIntegrableFamily actualOrbit
      domination z actualOrbitSummable upperOrbitSummable

/-- The same bound expressed with the named, summability-restricted direct
upper class sum from equation (5.33). -/
theorem definition512Equation533ActualErrorOrbitSum_abs_le_upperSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (actualOrbit : Definition512Equation533IntegratedActualErrorOrbit
      d ell parameters s)
    (domination : Definition512Equation533ActualErrorOrbitDomination
      parameters s realizations density upperIntegrableFamily actualOrbit)
    (z : PaperConfiguration d s)
    (actualOrbitSummable :
      Definition512Equation533ActualErrorOrbitSummable actualOrbit z)
    (upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density upperIntegrableFamily z))
    (upperClassSummable : Definition511FErrorEquation532UpperSummable
      parameters s realizations naturality density densityInvariant
        upperIntegrableFamily z) :
    |definition512Equation533ActualErrorOrbitSum actualOrbit z
        actualOrbitSummable| ≤
      definition511FErrorEquation532UpperSum parameters s realizations
        naturality density densityInvariant upperIntegrableFamily z
          upperClassSummable := by
  unfold definition511FErrorEquation532UpperSum
  exact definition512Equation533ActualErrorOrbitSum_abs_le_upperClassTsum
    parameters s realizations naturality density densityInvariant
      upperIntegrableFamily actualOrbit domination z actualOrbitSummable
      upperOrbitSummable

end

end Boltzmann.HardSphere
