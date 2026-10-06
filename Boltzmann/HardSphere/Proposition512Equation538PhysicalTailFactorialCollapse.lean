module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Proposition512Equation537SubsetNormalization
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalMarginalTailBridge

/-!
# Physical tail factorial collapse in equation (5.38)

For one fixed Definition-5.11 class and one shifted ambient index
`n = (|M|_p - s) + k`, the concrete equation-(5.38) term has three finite
combinatorial layers.  The ambient grand-canonical coefficient is `1 / n!`;
the retained nonroot labels form a fixed-cardinality powerset; and each
honest residual placement fiber is a quotient of the `( |M|_p - s )!`
fixed-carrier placement family.

This file collapses those layers without supplying any missing physical
invariance.  For every admissible tail subset, an anchor and its explicit
`Faithful` proof are required.  Constancy of the concrete coupled
Penrose-marginal evaluation on the anchored placement orbit and constancy of
the resulting normalized value across tail subsets are separate hypotheses.
These assumptions in particular rule out silently replacing an empty
residual fiber by a factorial multiplicity.

The resulting coefficient is exactly `1 / k!`: the residual factorial
cancels the fixed `1 / (|M|_p - s)!` produced by the powerset collapse.  A
final corollary isolates the remaining physical input needed by the
termwise bridge: identification of the common normalized value with the
unweighted post-`L1` Penrose tail integral.  No covariance, representative
choice, integrability, or infinite-series interchange is manufactured here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Concrete regular placement values -/

/-- The concrete coupled Penrose-marginal scalar attached to one regular
residual placement.  This is exactly the summand occurring inside
`definition538PhysicalRegularCollapsedAmbientSubsetTerm`. -/
def definition538PhysicalRegularCoupledPlacementValue
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalRegularAmbientTailSubsetIndex
      definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber indexed.2) :
    ℝ :=
  let evaluation := configurations indexed placement
  definition538PhysicalRegularRetainedPenroseMarginal data i penrose
    evaluation.retained evaluation.labels evaluation.configuration

/-- The ambient-subset term is the original `1 / n!` coefficient times the
genuine residual `tsum` of concrete coupled placement values. -/
theorem definition538PhysicalRegularCollapsedAmbientSubsetTerm_eq
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalRegularAmbientTailSubsetIndex
      definition511Class) :
    definition538PhysicalRegularCollapsedAmbientSubsetTerm data i penrose
        definition511Class configurations indexed =
      definition48InverseFactorialReal indexed.1 *
        ∑' placement :
            Definition537PhysicalRegularTailPlacementFiber indexed.2,
          definition538PhysicalRegularCoupledPlacementValue data i penrose
            definition511Class configurations indexed placement :=
  rfl

/-! ## The unweighted regular post-`L1` target -/

/-- The physical pullback of the retained Penrose operator applied to the
unweighted `k`-particle signed tail integral.  Unlike
`definition538PhysicalRegularRetainedPostL1SummandPullback`, this definition
does not yet contain the grand-canonical coefficient `1 / k!`. -/
def definition538PhysicalRegularRetainedPostL1TailIntegralPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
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
      definition48TruncatedSignedCorrelationTailIntegral data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k))

/-- Real linearity places the `1 / k!` coefficient outside the retained
Penrose operator.  This is a finite algebraic identity, not an interchange
of the operator with an infinite sum. -/
theorem
    definition538PhysicalRegularRetainedPostL1SummandPullback_eq_inverseFactorial_mul_tailIntegralPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (k : ℕ)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1))) :
    definition538PhysicalRegularRetainedPostL1SummandPullback data
        realBoundary i penrose retained labels k configuration =
      definition48InverseFactorialReal k *
        definition538PhysicalRegularRetainedPostL1TailIntegralPullback data i
          penrose retained labels k configuration := by
  unfold definition538PhysicalRegularRetainedPostL1SummandPullback
  unfold definition538PhysicalRegularRetainedPostL1TailIntegralPullback
  simp only [definition48TruncatedSignedCorrelationSummand]
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s
    (definition510Equation517PhysicalRegularRetainedToExactF retained)
  let tail : Boltzmann.Configuration d
      molecule.molecule.data.incidence.lineCount → ℝ :=
    fun z ↦ definition48TruncatedSignedCorrelationTailIntegral data
      (definition48PreviousLayerOfFin i)
      molecule.molecule.data.incidence.lineCount z k
  change definition538PhysicalRetainedNormalizedPullback retained.1 labels
      (penrose molecule (definition48InverseFactorialReal k • tail))
        configuration =
    definition48InverseFactorialReal k *
      definition538PhysicalRetainedNormalizedPullback retained.1 labels
        (penrose molecule tail) configuration
  rw [map_smul]
  rfl

/-! ## Explicit finite-collapse data -/

/-- All non-algebraic input needed to collapse one shifted regular ambient
term.  The anchor field explicitly witnesses that every admissible subset
has a nonempty honest residual placement fiber. -/
structure Definition538PhysicalRegularTailFactorialCollapseData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (k : ℕ) where
  /-- The paper's root-count range condition. -/
  s_le_particleCount :
    s ≤ definition537Definition511FParticleCount definition511Class
  /-- A scalar assigned to every raw tail subset; only its values on the
  fixed-cardinality powerset are used. -/
  normalizedValue : Finset
    (Fin (definition537Definition511FParticleCount definition511Class - s + k)) →
      ℝ
  /-- An explicit admissible reference subset. -/
  referenceSubset : Finset
    (Fin (definition537Definition511FParticleCount definition511Class - s + k))
  referenceSubset_mem :
    referenceSubset ∈ Finset.powersetCard
      (definition537Definition511FParticleCount definition511Class - s)
      (Finset.univ : Finset
        (Fin (definition537Definition511FParticleCount definition511Class - s + k)))
  /-- A concrete representative anchored in every honest residual fiber. -/
  anchor : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class,
    Definition537PhysicalRegularTailPlacementAnchor definition511Class subset
  /-- Strict quotienting is injective on every anchored placement family. -/
  faithful : ∀ subset, (anchor subset).Faithful
  /-- The coupled Penrose-marginal evaluation is constant on each anchored
  fixed-carrier placement family. -/
  placement_constant : ∀ subset,
    (anchor subset).TermConstant
      (definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩)
  /-- The anchored concrete value is the declared normalized subset value. -/
  anchor_value : ∀ subset,
    definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩
        (anchor subset).baseFiber =
      normalizedValue subset.1
  /-- The normalized value is constant across the complete admissible
  fixed-cardinality powerset. -/
  subset_constant : Definition537SubsetTermConstant
    (n := definition537Definition511FParticleCount definition511Class - s + k)
    (m := definition537Definition511FParticleCount definition511Class)
    (s := s) normalizedValue

namespace Definition538PhysicalRegularTailFactorialCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- Faithfulness and placement covariance collapse one honest residual
`tsum` to the explicit residual factorial times its normalized value. -/
theorem residual_tsum_eq_factorial_mul_normalizedValue
    (collapse : Definition538PhysicalRegularTailFactorialCollapseData data i
      penrose definition511Class configurations k)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
      definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩ placement) =
      ((definition537Definition511FParticleCount definition511Class - s).factorial :
        ℝ) * collapse.normalizedValue subset.1 := by
  calc
    (∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
        definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩ placement) =
        ((definition537Definition511FParticleCount definition511Class - s).factorial :
          ℝ) *
          definition538PhysicalRegularCoupledPlacementValue data i penrose
            definition511Class configurations
            ⟨definition537Definition511FParticleCount definition511Class - s + k,
              subset⟩
            (collapse.anchor subset).baseFiber :=
      (collapse.anchor subset).tsum_eq_factorial_mul
        (collapse.faithful subset)
        (definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩)
        (collapse.placement_constant subset)
    _ = ((definition537Definition511FParticleCount definition511Class - s).factorial :
          ℝ) * collapse.normalizedValue subset.1 := by
      rw [collapse.anchor_value subset]

/-- The exact finite combinatorial collapse at
`n = (|M|_p - s) + k`.  The residual factorial and the fixed-cardinality
powerset coefficient cancel all but the printed `1 / k!`. -/
theorem fixedAmbient_eq_inverseFactorial_mul_normalizedValue
    (collapse : Definition538PhysicalRegularTailFactorialCollapseData data i
      penrose definition511Class configurations k) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      definition48InverseFactorialReal k *
        collapse.normalizedValue collapse.referenceSubset := by
  let m := definition537Definition511FParticleCount definition511Class
  let n := m - s + k
  let q := m - s
  have q_le_n : q ≤ n := by
    dsimp [q, n]
    omega
  have scaledConstant : Definition537SubsetTermConstant
      (n := n) (m := m) (s := s)
      (fun subset ↦ ((q.factorial : ℝ) * collapse.normalizedValue subset)) := by
    intro first first_mem second second_mem
    change (q.factorial : ℝ) * collapse.normalizedValue first =
      (q.factorial : ℝ) * collapse.normalizedValue second
    congr 1
    exact collapse.subset_constant first (by simpa [m, n, q] using first_mem)
      second (by simpa [m, n, q] using second_mem)
  calc
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n =
        ∑ subset : Definition537PhysicalRegularAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ∑' placement :
                Definition537PhysicalRegularTailPlacementFiber subset,
              definition538PhysicalRegularCoupledPlacementValue data i penrose
                definition511Class configurations ⟨n, subset⟩ placement := by
      rw [definition538PhysicalRegularCollapsedFixedAmbientTerm, tsum_fintype]
      apply Finset.sum_congr rfl
      intro subset _
      exact definition538PhysicalRegularCollapsedAmbientSubsetTerm_eq
        data i penrose definition511Class configurations ⟨n, subset⟩
    _ = ∑ subset : Definition537PhysicalRegularAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ((q.factorial : ℝ) * collapse.normalizedValue subset.1) := by
      apply Finset.sum_congr rfl
      intro subset _
      rw [collapse.residual_tsum_eq_factorial_mul_normalizedValue subset]
    _ = ∑ subset ∈ Finset.powersetCard q
            (Finset.univ : Finset (Fin n)),
          definition48InverseFactorialReal n *
            ((q.factorial : ℝ) * collapse.normalizedValue subset) := by
      rw [← Finset.sum_subtype
        (Finset.powersetCard q (Finset.univ : Finset (Fin n)))
        (fun _subset ↦ Iff.rfl)
        (fun subset ↦ definition48InverseFactorialReal n *
          ((q.factorial : ℝ) * collapse.normalizedValue subset))]
    _ = (definition48InverseFactorialReal q *
            definition48InverseFactorialReal (n - q)) *
          ((q.factorial : ℝ) *
            collapse.normalizedValue collapse.referenceSubset) := by
      exact definition537_sum_inverseFactorialReal_mul_nonrootSubsetTerm
        (n := n) (m := m) (s := s)
        (fun subset ↦ (q.factorial : ℝ) * collapse.normalizedValue subset)
        collapse.referenceSubset collapse.referenceSubset_mem scaledConstant
        collapse.s_le_particleCount q_le_n
    _ = definition48InverseFactorialReal k *
          collapse.normalizedValue collapse.referenceSubset := by
      have complement_eq : n - q = k := by
        dsimp [n, q]
        omega
      rw [complement_eq, definition48InverseFactorialReal_eq]
      have qFactorial_ne : (q.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- The termwise regular bridge after the finite combinatorics have been
discharged.  Its sole remaining equality premise identifies the common
normalized scalar with the unweighted physical Penrose tail integral for a
representative of the same Definition-5.11 class. -/
theorem fixedAmbient_eq_regularPostL1SummandPullback
    {Ntarget : ℕ}
    (collapse : Definition538PhysicalRegularTailFactorialCollapseData data i
      penrose definition511Class configurations k)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (target : Definition510Equation517PhysicalRegularRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : NormalizedLineLabeling target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (reference_value :
      collapse.normalizedValue collapse.referenceSubset =
        definition538PhysicalRegularRetainedPostL1TailIntegralPullback data i
          penrose target labels k targetConfiguration) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      definition538PhysicalRegularRetainedPostL1SummandPullback data
        realBoundary i penrose target labels k targetConfiguration := by
  rw [collapse.fixedAmbient_eq_inverseFactorial_mul_normalizedValue,
    reference_value,
    ← definition538PhysicalRegularRetainedPostL1SummandPullback_eq_inverseFactorial_mul_tailIntegralPullback]

end Definition538PhysicalRegularTailFactorialCollapseData

/-! ## Signed exact-error placement values -/

/-- The concrete signed exact-error coupled Penrose-marginal scalar inside
one honest residual placement fiber. -/
def definition538PhysicalErrorCoupledPlacementValue
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalErrorAmbientTailSubsetIndex
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber indexed.2) : ℝ :=
  let evaluation := configurations indexed placement
  definition538PhysicalErrorRetainedPenroseMarginal data i penrose
    evaluation.retained evaluation.labels evaluation.configuration

/-- The exact-error ambient-subset term retains the original `1 / n!`
coefficient and the genuine signed residual `tsum`. -/
theorem definition538PhysicalErrorCollapsedAmbientSubsetTerm_eq
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (indexed : Definition538PhysicalErrorAmbientTailSubsetIndex
      definition511Class) :
    definition538PhysicalErrorCollapsedAmbientSubsetTerm data i penrose
        definition511Class configurations indexed =
      definition48InverseFactorialReal indexed.1 *
        ∑' placement : Definition537PhysicalErrorTailPlacementFiber indexed.2,
          definition538PhysicalErrorCoupledPlacementValue data i penrose
            definition511Class configurations indexed placement :=
  rfl

/-! ## The unweighted signed exact-error post-`L1` target -/

/-- The exact-error physical pullback of the retained Penrose operator
applied to the unweighted signed `k`-particle tail integral. -/
def definition538PhysicalErrorRetainedPostL1TailIntegralPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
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
      definition48TruncatedSignedCorrelationTailIntegral data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k))

/-- Real linearity extracts the finite `1 / k!` coefficient from the signed
exact-error retained Penrose operator. -/
theorem
    definition538PhysicalErrorRetainedPostL1SummandPullback_eq_inverseFactorial_mul_tailIntegralPullback
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (k : ℕ)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1))) :
    definition538PhysicalErrorRetainedPostL1SummandPullback data realBoundary i
        penrose retained labels k configuration =
      definition48InverseFactorialReal k *
        definition538PhysicalErrorRetainedPostL1TailIntegralPullback data i
          penrose retained labels k configuration := by
  unfold definition538PhysicalErrorRetainedPostL1SummandPullback
  unfold definition538PhysicalErrorRetainedPostL1TailIntegralPullback
  simp only [definition48TruncatedSignedCorrelationSummand]
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters48.definition57ParametersAt i) (i.1 + 1) s
    (definition510Equation517PhysicalErrorRetainedToExactFError retained)
  let tail : Boltzmann.Configuration d
      molecule.molecule.data.incidence.lineCount → ℝ :=
    fun z ↦ definition48TruncatedSignedCorrelationTailIntegral data
      (definition48PreviousLayerOfFin i)
      molecule.molecule.data.incidence.lineCount z k
  change definition538PhysicalRetainedNormalizedPullback retained.1 labels
      (penrose molecule (definition48InverseFactorialReal k • tail))
        configuration =
    definition48InverseFactorialReal k *
      definition538PhysicalRetainedNormalizedPullback retained.1 labels
        (penrose molecule tail) configuration
  rw [map_smul]
  rfl

/-! ## Explicit signed exact-error finite-collapse data -/

/-- The complete explicit combinatorial and covariance input for one
shifted signed exact-error ambient term.  This is not an unsigned majorant. -/
structure Definition538PhysicalErrorTailFactorialCollapseData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (k : ℕ) where
  s_le_particleCount :
    s ≤ definition537Definition511FErrorParticleCount definition511Class
  normalizedValue : Finset (Fin
    (definition537Definition511FErrorParticleCount definition511Class - s + k)) →
      ℝ
  referenceSubset : Finset (Fin
    (definition537Definition511FErrorParticleCount definition511Class - s + k))
  referenceSubset_mem :
    referenceSubset ∈ Finset.powersetCard
      (definition537Definition511FErrorParticleCount definition511Class - s)
      (Finset.univ : Finset (Fin
        (definition537Definition511FErrorParticleCount definition511Class - s + k)))
  anchor : ∀ subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class,
    Definition537PhysicalErrorTailPlacementAnchor definition511Class subset
  faithful : ∀ subset, (anchor subset).Faithful
  placement_constant : ∀ subset,
    (anchor subset).TermConstant
      (definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩)
  anchor_value : ∀ subset,
    definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩
        (anchor subset).baseFiber =
      normalizedValue subset.1
  subset_constant : Definition537SubsetTermConstant
    (n := definition537Definition511FErrorParticleCount definition511Class - s + k)
    (m := definition537Definition511FErrorParticleCount definition511Class)
    (s := s) normalizedValue

namespace Definition538PhysicalErrorTailFactorialCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511FError
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- The signed exact-error residual `tsum` is the explicit residual
factorial times its normalized value. -/
theorem residual_tsum_eq_factorial_mul_normalizedValue
    (collapse : Definition538PhysicalErrorTailFactorialCollapseData data i
      penrose definition511Class configurations k)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
      definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩ placement) =
      ((definition537Definition511FErrorParticleCount definition511Class - s).factorial :
        ℝ) * collapse.normalizedValue subset.1 := by
  calc
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
        definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩ placement) =
        ((definition537Definition511FErrorParticleCount definition511Class - s).factorial :
          ℝ) *
          definition538PhysicalErrorCoupledPlacementValue data i penrose
            definition511Class configurations
            ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
              subset⟩
            (collapse.anchor subset).baseFiber :=
      (collapse.anchor subset).tsum_eq_factorial_mul
        (collapse.faithful subset)
        (definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩)
        (collapse.placement_constant subset)
    _ = ((definition537Definition511FErrorParticleCount definition511Class - s).factorial :
          ℝ) * collapse.normalizedValue subset.1 := by
      rw [collapse.anchor_value subset]

/-- Exact signed exact-error factorial collapse at the shifted ambient
index.  No absolute value or unsigned error operator is introduced. -/
theorem fixedAmbient_eq_inverseFactorial_mul_normalizedValue
    (collapse : Definition538PhysicalErrorTailFactorialCollapseData data i
      penrose definition511Class configurations k) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      definition48InverseFactorialReal k *
        collapse.normalizedValue collapse.referenceSubset := by
  let m := definition537Definition511FErrorParticleCount definition511Class
  let n := m - s + k
  let q := m - s
  have q_le_n : q ≤ n := by
    dsimp [q, n]
    omega
  have scaledConstant : Definition537SubsetTermConstant
      (n := n) (m := m) (s := s)
      (fun subset ↦ ((q.factorial : ℝ) * collapse.normalizedValue subset)) := by
    intro first first_mem second second_mem
    change (q.factorial : ℝ) * collapse.normalizedValue first =
      (q.factorial : ℝ) * collapse.normalizedValue second
    congr 1
    exact collapse.subset_constant first (by simpa [m, n, q] using first_mem)
      second (by simpa [m, n, q] using second_mem)
  calc
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n =
        ∑ subset : Definition537PhysicalErrorAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
              definition538PhysicalErrorCoupledPlacementValue data i penrose
                definition511Class configurations ⟨n, subset⟩ placement := by
      rw [definition538PhysicalErrorCollapsedFixedAmbientTerm, tsum_fintype]
      apply Finset.sum_congr rfl
      intro subset _
      exact definition538PhysicalErrorCollapsedAmbientSubsetTerm_eq
        data i penrose definition511Class configurations ⟨n, subset⟩
    _ = ∑ subset : Definition537PhysicalErrorAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ((q.factorial : ℝ) * collapse.normalizedValue subset.1) := by
      apply Finset.sum_congr rfl
      intro subset _
      rw [collapse.residual_tsum_eq_factorial_mul_normalizedValue subset]
    _ = ∑ subset ∈ Finset.powersetCard q
            (Finset.univ : Finset (Fin n)),
          definition48InverseFactorialReal n *
            ((q.factorial : ℝ) * collapse.normalizedValue subset) := by
      rw [← Finset.sum_subtype
        (Finset.powersetCard q (Finset.univ : Finset (Fin n)))
        (fun _subset ↦ Iff.rfl)
        (fun subset ↦ definition48InverseFactorialReal n *
          ((q.factorial : ℝ) * collapse.normalizedValue subset))]
    _ = (definition48InverseFactorialReal q *
            definition48InverseFactorialReal (n - q)) *
          ((q.factorial : ℝ) *
            collapse.normalizedValue collapse.referenceSubset) := by
      exact definition537_sum_inverseFactorialReal_mul_nonrootSubsetTerm
        (n := n) (m := m) (s := s)
        (fun subset ↦ (q.factorial : ℝ) * collapse.normalizedValue subset)
        collapse.referenceSubset collapse.referenceSubset_mem scaledConstant
        collapse.s_le_particleCount q_le_n
    _ = definition48InverseFactorialReal k *
          collapse.normalizedValue collapse.referenceSubset := by
      have complement_eq : n - q = k := by
        dsimp [n, q]
        omega
      rw [complement_eq, definition48InverseFactorialReal_eq]
      have qFactorial_ne : (q.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- The signed exact-error termwise bridge with all factorial and finite
subset bookkeeping discharged.  The remaining premise is only the physical
identification of the common normalized scalar. -/
theorem fixedAmbient_eq_errorPostL1SummandPullback
    {Ntarget : ℕ}
    (collapse : Definition538PhysicalErrorTailFactorialCollapseData data i
      penrose definition511Class configurations k)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (_targetClass :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass target.1,
            target.2⟩ =
        definition511Class)
    (labels : NormalizedLineLabeling target.1.1.data.incidence)
    (targetConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass target.1)))
    (reference_value :
      collapse.normalizedValue collapse.referenceSubset =
        definition538PhysicalErrorRetainedPostL1TailIntegralPullback data i
          penrose target labels k targetConfiguration) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      definition538PhysicalErrorRetainedPostL1SummandPullback data realBoundary
        i penrose target labels k targetConfiguration := by
  rw [collapse.fixedAmbient_eq_inverseFactorial_mul_normalizedValue,
    reference_value,
    ← definition538PhysicalErrorRetainedPostL1SummandPullback_eq_inverseFactorial_mul_tailIntegralPullback]

end Definition538PhysicalErrorTailFactorialCollapseData

end

end Boltzmann.HardSphere
