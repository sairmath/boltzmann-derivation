module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ActualError
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525FullSourceReindexing
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardFiberOperators
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526PaperRootRealizedRange
public import Boltzmann.HardSphere.Proposition512Equation536GrandCanonicalFullFlow

/-!
# The strict physical equation-(5.17) source in equation (5.36)

For one ambient particle number `N`, this file keeps the complete physical
equation-(5.25) source operator on the structural quotient restricted to the
paper's root condition `r(M) = [s]`.  The restricted equation-(5.25)
equivalence first transports that concrete family to paper-root created
classes.  Its canonical zero extension to the broad created carrier is then
pushed through unconditional forward-fiber summation to the established
strict physical pair carrier.  Consequently, the pair family keeps its
existing broad public type while having singleton support on the realized
paper-root range and vanishing off that range by construction.

The sole source-expansion field below is deliberately specialized to the
previous-layer signed density used in equation (5.35).  The current full-flow
API has a summability proof for that density, not a universally summable
linear operator on every real-valued function.  Stating an operator equality
for arbitrary inputs would therefore be stronger than the available source.

This module does not construct the equation-(5.25) geometric realizations;
they remain explicit data.  Its extensional bijection boundary is the proved
global equation-(5.25) theorem.  The module also does not identify the
regular retained branch with the paper's Penrose block followed by
complementary flow, or identify the retained error operator with an
equation-(5.32) majorant.  Those are separate physical factorization, `O1`,
and coordinate-locality layers.
-/

@[expose] public section

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## One fixed ambient source -/

/-- The geometric equation-(5.25) data at one ambient particle number.
Keeping this finite bundle separate prevents the later analytic boundary
from repeating a large dependent source-operator expression. -/
structure Definition536Equation517PhysicalAmbientSourceCore
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) (s_le_N : s ≤ N) where
  two_le_Lambda :
    2 ≤ (parameters.definition57ParametersAt i).Lambda
  createdRealizations :
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) →
      Definition510Equation525PhysicalCreatedOperatorRealization
        d parameters.epsilon parameters.tau target
  allowedBoundaries :
    (source : Definition510Equation525PhysicalSourceRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) →
      Definition510Equation525PhysicalSourceAllowedBoundary
        (family.truncated N) source
  natural :
    Definition510Equation525PhysicalFullSourceDataNatural
      (family.truncated N) two_le_Lambda createdRealizations
        allowedBoundaries

namespace Definition536Equation517PhysicalAmbientSourceCore

/-- The complete concrete equation-(5.25) source family carried by the
geometric source bundle. -/
def sourceOperators
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (core : Definition536Equation517PhysicalAmbientSourceCore
      data i family N s_le_N) :
    Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun sourceClass ↦
    definition510Equation525PhysicalFullExtensionalSourceClassOperator
      (family.truncated N) core.two_le_Lambda core.createdRealizations
        core.allowedBoundaries core.natural sourceClass.1

end Definition536Equation517PhysicalAmbientSourceCore

/-- The full truncated flow applied to the preceding signed density at one
ambient particle number. -/
def definition536Equation517PreviousSignedFullFlow
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) : Definition57Function (Definition51FullConfiguration d N) :=
  definition56TruncatedFullFlowOperator
    (family.truncated N) parameters.tau
    (definition536PreviousSignedSectorDensity data i N)
    (definition536_previousSignedSectorDensity_fullFlowFiberSummable
      data i (family.truncated N) (family.compatibility N))

/-- Concrete physical source data for equation (5.17) at one ambient
particle number `N`.

All source summands are the actual paper-root equation-(5.25) operators
constructed from certified created-molecule dynamics and the exact `AL(F)`
multiplier.  The final field identifies their restricted series with the
full truncated-flow operator only on the preceding signed density required
by equation (5.36). -/
structure Definition536Equation517PhysicalAmbientSourceData
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) (s_le_N : s ≤ N) where
  core : Definition536Equation517PhysicalAmbientSourceCore
    data i family N s_le_N
  sourcePointwiseSummable :
    Definition57PointwiseSummableLinearOperatorFamily core.sourceOperators
  fullFlow_eq_sourceSeries_previousSigned :
    definition536Equation517PreviousSignedFullFlow data i family N =
      definition57LinearOperatorSeries core.sourceOperators
        sourcePointwiseSummable
        (definition536PreviousSignedSectorDensity data i N)

namespace Definition536Equation517PhysicalAmbientSourceData

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}

/-- The complete equation-(5.25) source operators on paper-root structural
source classes. -/
def sourceOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  boundary.core.sourceOperators

/-- The reconstructed paper-root created-class operator family supplied by
the equation-(5.25) source data and the proved extensional boundary. -/
def createdOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation525PhysicalPaperRootCreatedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun createdClass ↦
    definition510Equation525PhysicalReconstructedFullCreatedClassOperator
      (family.truncated N) boundary.core.two_le_Lambda
        boundary.core.createdRealizations boundary.core.allowedBoundaries
        boundary.core.natural.createdNatural
        (.ofBoundary boundary.core.natural
          (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
            (N := N) (ell := i.1 + 1) (s := s)
            (parameters := parameters.definition57ParametersAt i)
            (s_le_N := s_le_N)))
        createdClass.1

/-- On the restricted equation-(5.25) equivalence, the concrete source
operator is exactly its reconstructed paper-root created operator. -/
theorem sourceOperator_eq_createdOperator
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (sourceClass :
      Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) :
    boundary.sourceOperators sourceClass =
      boundary.createdOperators
        (definition510Equation525PhysicalPaperRootExtensionalEquiv
          (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
            (N := N) (ell := i.1 + 1) (s := s)
            (parameters := parameters.definition57ParametersAt i)
            (s_le_N := s_le_N)) sourceClass) := by
  unfold sourceOperators
  unfold Definition536Equation517PhysicalAmbientSourceCore.sourceOperators
  unfold createdOperators
  exact
    definition510Equation525PhysicalFullExtensionalClassOperator_compatible_of_boundary
      (family.truncated N) boundary.core.two_le_Lambda
      boundary.core.createdRealizations boundary.core.allowedBoundaries
      boundary.core.natural
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_N)) sourceClass.1

/-- Pointwise summability of the paper-root reconstructed created-class
family follows by the restricted equation-(5.25) equivalence. -/
theorem createdOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.createdOperators := by
  intro density output
  let reindex :=
    definition510Equation525PhysicalPaperRootExtensionalEquiv
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_N))
  have composedSummable : Summable (fun sourceClass ↦
      boundary.createdOperators (reindex sourceClass) density output) :=
    (boundary.sourcePointwiseSummable density output).congr
      (fun sourceClass ↦ congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator density output)
        (boundary.sourceOperator_eq_createdOperator sourceClass))
  exact reindex.summable_iff.mp composedSummable

/-- Canonically extend the honest paper-root created family by zero to the
existing broad created carrier.  This is a definition, not an assumption
that an independently supplied broad family happens to vanish off support. -/
private def zeroExtendedCreatedOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation525PhysicalCreatedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) := by
  classical
  exact fun createdClass ↦
    if paperRoots :
        Definition510Equation525PhysicalCreatedClassHasPaperRoots createdClass
    then boundary.createdOperators ⟨createdClass, paperRoots⟩
    else 0

@[simp]
private theorem zeroExtendedCreatedOperators_apply
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) :
    boundary.zeroExtendedCreatedOperators createdClass.1 =
      boundary.createdOperators createdClass := by
  classical
  simp [zeroExtendedCreatedOperators, createdClass.2]

private theorem zeroExtendedCreatedOperators_eq_zero_of_not_paperRoots
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N)
    (notPaperRoots :
      ¬ Definition510Equation525PhysicalCreatedClassHasPaperRoots
        createdClass) :
    boundary.zeroExtendedCreatedOperators createdClass = 0 := by
  classical
  simp [zeroExtendedCreatedOperators, notPaperRoots]

/-- Zero extension preserves pointwise summability from the paper-root
created subtype to the established broad carrier. -/
private theorem zeroExtendedCreatedOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.zeroExtendedCreatedOperators := by
  intro density output
  have offRange : ∀ createdClass ∉ Set.range
      (Subtype.val :
        Definition510Equation525PhysicalPaperRootCreatedClass
            N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
          Definition510Equation525PhysicalCreatedClass
            N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N),
      boundary.zeroExtendedCreatedOperators createdClass density output = 0 := by
    intro createdClass notInRange
    by_cases paperRoots :
        Definition510Equation525PhysicalCreatedClassHasPaperRoots createdClass
    · exact False.elim (notInRange ⟨⟨createdClass, paperRoots⟩, rfl⟩)
    · rw [boundary.zeroExtendedCreatedOperators_eq_zero_of_not_paperRoots
        createdClass paperRoots]
      rfl
  have reindex := Function.Injective.summable_iff
    (g := Subtype.val) Subtype.val_injective offRange
  have composition :
      (fun createdClass ↦
          boundary.zeroExtendedCreatedOperators createdClass density output) ∘
          (Subtype.val :
            Definition510Equation525PhysicalPaperRootCreatedClass
                N (i.1 + 1) s
                  (parameters.definition57ParametersAt i) s_le_N →
              Definition510Equation525PhysicalCreatedClass
                N (i.1 + 1) s
                  (parameters.definition57ParametersAt i) s_le_N) =
        fun createdClass ↦
          boundary.createdOperators createdClass density output := by
    funext createdClass
    change boundary.zeroExtendedCreatedOperators createdClass.1 density output =
      boundary.createdOperators createdClass density output
    rw [boundary.zeroExtendedCreatedOperators_apply createdClass]
  rw [composition] at reindex
  exact reindex.mp (boundary.createdOperators_pointwiseSummable density output)

/-- The paper-root created operator series is unchanged by canonical zero
extension to the broad created carrier. -/
private theorem createdOperatorSeries_eq_zeroExtendedCreatedOperatorSeries
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.createdOperators
        boundary.createdOperators_pointwiseSummable =
      definition57LinearOperatorSeries boundary.zeroExtendedCreatedOperators
        boundary.zeroExtendedCreatedOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  change (∑' createdClass, boundary.createdOperators createdClass density output) =
    ∑' createdClass,
      boundary.zeroExtendedCreatedOperators createdClass density output
  have support : Function.support (fun createdClass ↦
      boundary.zeroExtendedCreatedOperators createdClass density output) ⊆
      Set.range
        (Subtype.val :
          Definition510Equation525PhysicalPaperRootCreatedClass
              N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
            Definition510Equation525PhysicalCreatedClass
              N (i.1 + 1) s
                (parameters.definition57ParametersAt i) s_le_N) := by
    intro createdClass nonzero
    by_cases paperRoots :
        Definition510Equation525PhysicalCreatedClassHasPaperRoots createdClass
    · exact ⟨⟨createdClass, paperRoots⟩, rfl⟩
    · exact False.elim (nonzero (by
        change boundary.zeroExtendedCreatedOperators createdClass
          density output = 0
        rw [boundary.zeroExtendedCreatedOperators_eq_zero_of_not_paperRoots
          createdClass paperRoots]
        rfl))
  simpa only [zeroExtendedCreatedOperators_apply] using
    (Function.Injective.tsum_eq
      (g := Subtype.val) Subtype.val_injective support)

/-- Push the zero-extended paper-root created family to the broad physical
pair carrier by the existing equation-(5.26) forward-fiber machinery. -/
def physicalPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation526PhysicalForwardFiberOperator
    boundary.core.two_le_Lambda boundary.zeroExtendedCreatedOperators
      boundary.zeroExtendedCreatedOperators_pointwiseSummable

/-- Pointwise summability of the forward-fiber pair family is inherited from
the reconstructed created-class family. -/
theorem physicalPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalPairOperators :=
  definition510Equation526PhysicalForwardFiberOperatorsPointwiseSummable
    boundary.core.two_le_Lambda boundary.zeroExtendedCreatedOperators
      boundary.zeroExtendedCreatedOperators_pointwiseSummable

/-- On the realized paper-root range, the broad forward-fiber aggregate is
the unique paper-root created operator.  Any broad-carrier collision is
non-paper-root and is therefore killed by the defining zero extension. -/
theorem physicalPairOperators_image_eq_createdOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) :
    boundary.physicalPairOperators
        (definition510Equation526PhysicalPaperRootForwardMap
          boundary.core.two_le_Lambda createdClass) =
      boundary.createdOperators createdClass := by
  apply LinearMap.ext
  intro density
  funext output
  unfold physicalPairOperators
  rw [definition510Equation526PhysicalForwardFiberOperator_apply]
  let center : Definition510Equation526PhysicalForwardFiber
      boundary.core.two_le_Lambda
      (definition510Equation526PhysicalPaperRootForwardMap
        boundary.core.two_le_Lambda createdClass) :=
    ⟨createdClass.1, Set.mem_singleton_iff.mpr rfl⟩
  change (∑' other : Definition510Equation526PhysicalForwardFiber
      boundary.core.two_le_Lambda
      (definition510Equation526PhysicalPaperRootForwardMap
        boundary.core.two_le_Lambda createdClass),
      boundary.zeroExtendedCreatedOperators other.1 density output) =
    boundary.createdOperators createdClass density output
  calc
    (∑' other : Definition510Equation526PhysicalForwardFiber
        boundary.core.two_le_Lambda
        (definition510Equation526PhysicalPaperRootForwardMap
          boundary.core.two_le_Lambda createdClass),
        boundary.zeroExtendedCreatedOperators other.1 density output) =
      boundary.zeroExtendedCreatedOperators center.1 density output := by
      apply tsum_eq_single center
      intro other notCenter
      by_cases paperRoots :
          Definition510Equation525PhysicalCreatedClassHasPaperRoots other.1
      · exfalso
        apply notCenter
        apply Subtype.ext
        change other.1 = createdClass.1
        have paperClassEquality :
            (⟨other.1, paperRoots⟩ :
                Definition510Equation525PhysicalPaperRootCreatedClass
                  N (i.1 + 1) s
                    (parameters.definition57ParametersAt i) s_le_N) =
              createdClass := by
          apply definition510Equation526PhysicalPaperRootForwardMap_injective
            boundary.core.two_le_Lambda
          exact Set.mem_singleton_iff.mp other.2
        exact congrArg Subtype.val paperClassEquality
      · rw [boundary.zeroExtendedCreatedOperators_eq_zero_of_not_paperRoots
          other.1 paperRoots]
        rfl
    _ = boundary.createdOperators createdClass density output := by
      change boundary.zeroExtendedCreatedOperators createdClass.1 density output =
        boundary.createdOperators createdClass density output
      rw [boundary.zeroExtendedCreatedOperators_apply createdClass]

/-- The broad pair family vanishes outside the exact realized paper-root
range, including at pairs realized only by non-paper-root broad classes. -/
theorem physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (notInRange : pairClass ∉ Set.range
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_N) boundary.core.two_le_Lambda)) :
    boundary.physicalPairOperators pairClass = 0 := by
  apply LinearMap.ext
  intro density
  funext output
  unfold physicalPairOperators
  rw [definition510Equation526PhysicalForwardFiberOperator_apply]
  change (∑' createdClass : Definition510Equation526PhysicalForwardFiber
      boundary.core.two_le_Lambda pairClass,
      boundary.zeroExtendedCreatedOperators createdClass.1 density output) = 0
  rw [show
    (fun createdClass : Definition510Equation526PhysicalForwardFiber
        boundary.core.two_le_Lambda pairClass ↦
      boundary.zeroExtendedCreatedOperators createdClass.1 density output) =
      0 by
    funext createdClass
    by_cases paperRoots :
        Definition510Equation525PhysicalCreatedClassHasPaperRoots
          createdClass.1
    · exfalso
      apply notInRange
      refine ⟨⟨createdClass.1, paperRoots⟩, ?_⟩
      exact Set.mem_singleton_iff.mp createdClass.2
    · rw [boundary.zeroExtendedCreatedOperators_eq_zero_of_not_paperRoots
        createdClass.1 paperRoots]
      rfl]
  exact tsum_zero

/-- Exact restricted equation-(5.25) reindexing from paper-root source
classes to paper-root created classes. -/
theorem sourceOperatorSeries_eq_createdOperatorSeries
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries boundary.createdOperators
        boundary.createdOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  let reindex :=
    definition510Equation525PhysicalPaperRootExtensionalEquiv
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_N))
  change (∑' sourceClass,
      boundary.sourceOperators sourceClass density output) =
    ∑' createdClass, boundary.createdOperators createdClass density output
  calc
    (∑' sourceClass,
        boundary.sourceOperators sourceClass density output) =
      ∑' sourceClass,
        boundary.createdOperators (reindex sourceClass) density output := by
      apply tsum_congr
      intro sourceClass
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator density output)
        (boundary.sourceOperator_eq_createdOperator sourceClass)
    _ = ∑' createdClass,
        boundary.createdOperators createdClass density output :=
      reindex.tsum_eq
        (fun createdClass ↦
          boundary.createdOperators createdClass density output)

/-- Exact equality of the honest source series and the broad forward-fiber
pair series.  The middle broad created family is only the canonical zero
extension of the paper-root family. -/
theorem sourceOperatorSeries_eq_physicalPairOperatorSeries
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries boundary.physicalPairOperators
        boundary.physicalPairOperators_pointwiseSummable := by
  calc
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries boundary.createdOperators
        boundary.createdOperators_pointwiseSummable :=
      boundary.sourceOperatorSeries_eq_createdOperatorSeries
    _ = definition57LinearOperatorSeries
          boundary.zeroExtendedCreatedOperators
          boundary.zeroExtendedCreatedOperators_pointwiseSummable :=
      boundary.createdOperatorSeries_eq_zeroExtendedCreatedOperatorSeries
    _ = definition57LinearOperatorSeries boundary.physicalPairOperators
          boundary.physicalPairOperators_pointwiseSummable :=
      definition510Equation526PhysicalForwardFiberOperatorSeries_eq
        boundary.core.two_le_Lambda boundary.zeroExtendedCreatedOperators
          boundary.zeroExtendedCreatedOperators_pointwiseSummable

/-! ## Strict physical regular and error branches -/

/-- The forward-fiber operator family restricted to strict physical regular
pair classes. -/
def physicalRegularPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalRegularPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalPairOperators pairClass.1

/-- The forward-fiber operator family restricted to strict physical exact-
error pair classes. -/
def physicalErrorPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalErrorPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalPairOperators pairClass.1

/-- The regular physical pair branch is pointwise summable. -/
theorem physicalRegularPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalRegularPairOperators :=
  definition510Equation517Physical_regularPointwiseSummable
    boundary.physicalPairOperators
    boundary.physicalPairOperators_pointwiseSummable

/-- The exact-error physical pair branch is pointwise summable. -/
theorem physicalErrorPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalErrorPairOperators :=
  definition510Equation517Physical_errorPointwiseSummable
    boundary.physicalPairOperators
    boundary.physicalPairOperators_pointwiseSummable

/-- The actual retained error operator obtained by summing the genuine
strict physical discarded-complement fiber. -/
def physicalRetainedActualErrorOperator
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation517PhysicalErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation517PhysicalRetainedActualErrorOperator
    boundary.physicalErrorPairOperators
    boundary.physicalErrorPairOperators_pointwiseSummable

/-- The retained actual-error family is pointwise summable, with no new
analytic boundary. -/
theorem physicalRetainedActualErrorOperator_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalRetainedActualErrorOperator :=
  definition510Equation517Physical_retainedActualErrorPointwiseSummable
    boundary.physicalErrorPairOperators
    boundary.physicalErrorPairOperators_pointwiseSummable

/-! ## The source-facing fixed-`N` equation-(5.17) specialization -/

/-- On the previous signed density, the full truncated-flow output is the
strict physical pair-operator series. -/
theorem fullFlow_eq_physicalPairOperatorSeries_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      definition57LinearOperatorSeries boundary.physicalPairOperators
        boundary.physicalPairOperators_pointwiseSummable
        (definition536PreviousSignedSectorDensity data i N) := by
  change definition536Equation517PreviousSignedFullFlow data i family N = _
  rw [boundary.fullFlow_eq_sourceSeries_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      operator (definition536PreviousSignedSectorDensity data i N))
    boundary.sourceOperatorSeries_eq_physicalPairOperatorSeries

/-- The fixed-`N` physical equation-(5.17) split on the preceding signed
density, before collapsing the exact-error complement fiber. -/
theorem fullFlow_eq_regularPair_add_errorPair_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.physicalErrorPairOperators
          boundary.physicalErrorPairOperators_pointwiseSummable)
        (definition536PreviousSignedSectorDensity data i N) := by
  rw [boundary.fullFlow_eq_physicalPairOperatorSeries_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      operator (definition536PreviousSignedSectorDensity data i N))
    (definition510Equation517Physical_pairOperatorSeries_eq_regular_add_error
      boundary.physicalPairOperators
      boundary.physicalPairOperators_pointwiseSummable)

/-- The fixed-`N` physical equation-(5.17) split with the actual error branch
indexed only by strict physical retained error classes.  The inner
discarded-complement sum and every quotient multiplicity are preserved by
the proved strict fiber collapse. -/
theorem fullFlow_eq_regularPair_add_retainedActualError_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.physicalRetainedActualErrorOperator
          boundary.physicalRetainedActualErrorOperator_pointwiseSummable)
        (definition536PreviousSignedSectorDensity data i N) := by
  rw [boundary.fullFlow_eq_regularPair_add_errorPair_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable + operator)
        (definition536PreviousSignedSectorDensity data i N))
    (definition510Equation517Physical_errorPairOperatorSeries_eq_retainedActualError
      boundary.physicalErrorPairOperators
      boundary.physicalErrorPairOperators_pointwiseSummable)

end Definition536Equation517PhysicalAmbientSourceData

end

end Boltzmann.HardSphere
