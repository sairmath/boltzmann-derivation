module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalEquation517Source

/-!
# Paper-root realized support for physical equation (5.17)

The equation-(5.17) source is indexed by the exact paper-root range of the
physical equation-(5.26) forward map.  This module splits that range into
literal regular and exact-error branches, then records their retained images
and genuine complement fibers.

The existing broad pair and retained families remain available as canonical
zero extensions for downstream compatibility.  Their series are proved equal
to the realized-support series, and their unsupported retained fibers vanish.
No coverage of the broad printed-pair carrier is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-! ## Regular/error subtypes of the exact realized range -/

abbrev Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (two_le_Lambda : 2 ≤ parameters.Lambda) :=
  {pairClass :
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda //
    Definition510Equation526PhysicalPairClassIsRegular pairClass.1}

abbrev Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (two_le_Lambda : 2 ≤ parameters.Lambda) :=
  {pairClass :
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda //
    Definition510Equation526PhysicalPairClassIsError pairClass.1}

/-- The paper-root realized regular pair carrier includes into the broad
regular pair classes by forgetting the realized-range certificate.

Made public so that the composite defining realized retained support can be
unfolded outside this module.  Statement and proof are unchanged. -/
def definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation526PhysicalRegularPairClass
      N ell s parameters :=
  ⟨pairClass.1.1, pairClass.2⟩

/-- The paper-root realized exact-error pair carrier includes into the broad
exact-error pair classes by forgetting the realized-range certificate.

Made public so that the composite defining realized retained support can be
unfolded outside this module.  Statement and proof are unchanged. -/
def definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation526PhysicalErrorPairClass
      N ell s parameters :=
  ⟨pairClass.1.1, pairClass.2⟩

private theorem definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda) := by
  intro first second equality
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun pairClass : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters ↦ pairClass.1) equality

private theorem definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
      (definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda) := by
  intro first second equality
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun pairClass : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters ↦ pairClass.1) equality

/-! ## Honest retained support and its genuine fibers -/

def definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters :=
  definition510Equation517PhysicalRegularPairToRetainedClass
    (definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad two_le_Lambda pairClass)

def definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters :=
  definition510Equation517PhysicalErrorPairToRetainedClass
    (definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad two_le_Lambda pairClass)

abbrev Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (two_le_Lambda : 2 ≤ parameters.Lambda) :=
  Set.range
    (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda)

abbrev Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (two_le_Lambda : 2 ≤ parameters.Lambda) :=
  Set.range
    (definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda)

abbrev Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :=
  {pairClass : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda //
    definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
      two_le_Lambda pairClass = retained.1}

abbrev Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :=
  {pairClass : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
      N ell s parameters s_le_N two_le_Lambda //
    definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
      two_le_Lambda pairClass = retained.1}

private def definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N ell s parameters s_le_N two_le_Lambda)
    (fiber : Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
      two_le_Lambda retained) :
    Definition510Equation517PhysicalRegularDiscardedComplementFiber
      retained.1 :=
  ⟨definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad
      two_le_Lambda fiber.1,
    fiber.2⟩

private def definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda)
    (fiber : Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
      two_le_Lambda retained) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
      retained.1 :=
  ⟨definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad
      two_le_Lambda fiber.1,
    fiber.2⟩

private theorem definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :
    Function.Injective
      (definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad
        two_le_Lambda retained) := by
  intro first second equality
  apply Subtype.ext
  exact definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad_injective
    two_le_Lambda (congrArg Subtype.val equality)

private theorem definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :
    Function.Injective
      (definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad
        two_le_Lambda retained) := by
  intro first second equality
  apply Subtype.ext
  exact definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad_injective
    two_le_Lambda (congrArg Subtype.val equality)

def definition510Equation517PhysicalPaperRootRealizedRegularPairFiberEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
        N ell s parameters s_le_N two_le_Lambda ≃
      Σ retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
          N ell s parameters s_le_N two_le_Lambda,
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          two_le_Lambda retained where
  toFun pairClass :=
    ⟨⟨definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          two_le_Lambda pairClass, ⟨pairClass, rfl⟩⟩,
      ⟨pairClass, rfl⟩⟩
  invFun indexed := indexed.2.1
  left_inv pairClass := rfl
  right_inv indexed := by
    rcases indexed with ⟨retained, ⟨pairClass, projected⟩⟩
    have equality :
        (⟨definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
            two_le_Lambda pairClass, ⟨pairClass, rfl⟩⟩ :
          Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
            N ell s parameters s_le_N two_le_Lambda) = retained := by
      apply Subtype.ext
      exact projected
    cases equality
    rfl

def definition510Equation517PhysicalPaperRootRealizedErrorPairFiberEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
        N ell s parameters s_le_N two_le_Lambda ≃
      Σ retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
          N ell s parameters s_le_N two_le_Lambda,
        Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
          two_le_Lambda retained where
  toFun pairClass :=
    ⟨⟨definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
          two_le_Lambda pairClass, ⟨pairClass, rfl⟩⟩,
      ⟨pairClass, rfl⟩⟩
  invFun indexed := indexed.2.1
  left_inv pairClass := rfl
  right_inv indexed := by
    rcases indexed with ⟨retained, ⟨pairClass, projected⟩⟩
    have equality :
        (⟨definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
            two_le_Lambda pairClass, ⟨pairClass, rfl⟩⟩ :
          Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
            N ell s parameters s_le_N two_le_Lambda) = retained := by
      apply Subtype.ext
      exact projected
    cases equality
    rfl

/-- The exact realized range, not the broad printed carrier, splits into its
literal regular and error branches. -/
private def definition510Equation517PhysicalPaperRootRealizedRegularErrorEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda ≃
      Sum
        (Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N ell s parameters s_le_N two_le_Lambda)
        (Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N ell s parameters s_le_N two_le_Lambda) where
  toFun pairClass := by
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass.1
    · exact Sum.inl ⟨pairClass, regular⟩
    · exact Sum.inr
        ⟨pairClass,
          (definition510Equation526PhysicalPairClass_regular_or_error
            pairClass.1).resolve_left regular⟩
  invFun
    | Sum.inl regular => regular.1
    | Sum.inr error => error.1
  left_inv pairClass := by
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass.1 <;>
      simp [regular]
  right_inv branch := by
    classical
    rcases branch with regular | error
    · simp [regular.2]
    · have notRegular :
          ¬ Definition510Equation526PhysicalPairClassIsRegular
            error.1.1 := by
        intro regular
        exact definition510Equation526PhysicalPairClass_not_regular_and_error
          error.1.1 ⟨regular, error.2⟩
      simp [notRegular]

private theorem definition510Equation517PhysicalPaperRootRealized_tsum_eq_regular_add_error
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairTerm :
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda → ℝ)
    (pairSummable : Summable pairTerm) :
    (∑' pairClass, pairTerm pairClass) =
      (∑' regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N ell s parameters s_le_N two_le_Lambda,
        pairTerm regular.1) +
      ∑' error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N ell s parameters s_le_N two_le_Lambda,
        pairTerm error.1 := by
  let reindex := definition510Equation517PhysicalPaperRootRealizedRegularErrorEquiv
    (N := N) (ell := ell) (s := s) (parameters := parameters)
    (s_le_N := s_le_N) two_le_Lambda
  let splitTerm : Sum
      (Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
        N ell s parameters s_le_N two_le_Lambda)
      (Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
        N ell s parameters s_le_N two_le_Lambda) → ℝ :=
    Sum.elim (fun regular ↦ pairTerm regular.1)
      (fun error ↦ pairTerm error.1)
  have composed : splitTerm ∘ reindex = pairTerm := by
    funext pairClass
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass.1 <;>
      simp [reindex, splitTerm,
        definition510Equation517PhysicalPaperRootRealizedRegularErrorEquiv, regular]
  have splitSummable : Summable splitTerm := by
    apply reindex.summable_iff.mp
    simpa [composed] using pairSummable
  have regularSummable : Summable
      (fun regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N ell s parameters s_le_N two_le_Lambda ↦
        pairTerm regular.1) :=
    splitSummable.comp_injective Sum.inl_injective
  have errorSummable : Summable
      (fun error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N ell s parameters s_le_N two_le_Lambda ↦
        pairTerm error.1) :=
    splitSummable.comp_injective Sum.inr_injective
  calc
    (∑' pairClass, pairTerm pairClass) =
        ∑' pairClass, splitTerm (reindex pairClass) := by
      apply tsum_congr
      intro pairClass
      exact congrFun composed.symm pairClass
    _ = ∑' branch, splitTerm branch := reindex.tsum_eq splitTerm
    _ = (∑' regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N ell s parameters s_le_N two_le_Lambda,
        pairTerm regular.1) +
        ∑' error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N ell s parameters s_le_N two_le_Lambda,
        pairTerm error.1 :=
      (regularSummable.hasSum.sum errorSummable.hasSum).tsum_eq

/-! ## The ambient source restricted to the exact range -/

namespace Definition536Equation517PhysicalAmbientSourceData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}

private def definition510Equation517PhysicalPaperRootRealizedPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalPaperRootRealizedPairClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          boundary.core.two_le_Lambda →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalPairOperators pairClass.1

def definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          boundary.core.two_le_Lambda →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalRegularPairOperators
    (definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad
      boundary.core.two_le_Lambda pairClass)

def definition510Equation517PhysicalPaperRootRealizedErrorPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          boundary.core.two_le_Lambda →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalErrorPairOperators
    (definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad
      boundary.core.two_le_Lambda pairClass)

private theorem definition510Equation517PhysicalPaperRootRealizedPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators := by
  intro density output
  exact (boundary.physicalPairOperators_pointwiseSummable
    density output).subtype _

theorem definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators := by
  intro density output
  exact (boundary.physicalRegularPairOperators_pointwiseSummable
    density output).comp_injective
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad_injective
        boundary.core.two_le_Lambda)

theorem definition510Equation517PhysicalPaperRootRealizedErrorPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators := by
  intro density output
  exact (boundary.physicalErrorPairOperators_pointwiseSummable
    density output).comp_injective
      (definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad_injective
        boundary.core.two_le_Lambda)

/-- The source-to-range equivalence is operator-compatible using only the
proved singleton image theorem. -/
private theorem definition510Equation517PhysicalPaperRoot_sourceOperator_eq_realizedPairOperator
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (sourceClass :
      Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N) :
    boundary.sourceOperators sourceClass =
      boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
        (definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv
          boundary.core.two_le_Lambda
          (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
            (N := N) (ell := i.1 + 1) (s := s)
            (parameters := parameters48.definition57ParametersAt i)
            (s_le_N := s_le_N)) sourceClass) := by
  rw [boundary.sourceOperator_eq_createdOperator sourceClass]
  unfold definition510Equation517PhysicalPaperRootRealizedPairOperators
  rw [definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv_apply_val]
  exact
    (boundary.physicalPairOperators_image_eq_createdOperators
      (definition510Equation525PhysicalPaperRootExtensionalEquiv
        (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N)) sourceClass)).symm

/-- Direct source-to-realized-range reindexing.  This is independent of the
broad zero extension used for compatibility with older consumers. -/
private theorem definition510Equation517PhysicalPaperRoot_sourceOperatorSeries_eq_realizedPairOperatorSeries
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  let reindex :=
    definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv
      boundary.core.two_le_Lambda
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N))
  change (∑' sourceClass,
      boundary.sourceOperators sourceClass density output) =
    ∑' pairClass,
      boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
        pairClass density output
  calc
    (∑' sourceClass,
        boundary.sourceOperators sourceClass density output) =
      ∑' sourceClass,
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
          (reindex sourceClass) density output := by
      apply tsum_congr
      intro sourceClass
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator density output)
        (boundary.definition510Equation517PhysicalPaperRoot_sourceOperator_eq_realizedPairOperator
          sourceClass)
    _ = ∑' pairClass,
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
          pairClass density output :=
      reindex.tsum_eq
        (fun pairClass ↦
          boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
            pairClass density output)

/-- Exact equation-(5.17) branch split on the realized range itself. -/
private theorem definition510Equation517PhysicalPaperRoot_realizedPairOperatorSeries_eq_regular_add_error
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
        boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
          boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators
          boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  exact definition510Equation517PhysicalPaperRootRealized_tsum_eq_regular_add_error
    boundary.core.two_le_Lambda
    (fun pairClass ↦
      boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators
        pairClass density output)
    (boundary.definition510Equation517PhysicalPaperRootRealizedPairOperators_pointwiseSummable
      density output)

theorem definition510Equation517PhysicalPaperRoot_sourceOperatorSeries_eq_realizedRegular_add_error
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries
          boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators
          boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators_pointwiseSummable := by
  rw [boundary.definition510Equation517PhysicalPaperRoot_sourceOperatorSeries_eq_realizedPairOperatorSeries]
  exact boundary.definition510Equation517PhysicalPaperRoot_realizedPairOperatorSeries_eq_regular_add_error

/-- The legacy broad regular branch is only a zero extension of the honest
realized regular branch. -/
theorem definition510Equation517PhysicalPaperRoot_physicalRegularPairOperatorSeries_eq_realized
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.physicalRegularPairOperators
        boundary.physicalRegularPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  let inclusion := definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad
    (N := N) (ell := i.1 + 1) (s := s)
    (parameters := parameters48.definition57ParametersAt i)
    (s_le_N := s_le_N) boundary.core.two_le_Lambda
  have support : Function.support (fun pairClass ↦
      boundary.physicalRegularPairOperators pairClass density output) ⊆
      Set.range inclusion := by
    intro pairClass nonzero
    by_cases inRange : pairClass.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) boundary.core.two_le_Lambda)
    · let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N boundary.core.two_le_Lambda :=
        ⟨pairClass.1, inRange⟩
      let regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N boundary.core.two_le_Lambda :=
        ⟨realized, pairClass.2⟩
      exact ⟨regular, rfl⟩
    · exfalso
      apply nonzero
      change boundary.physicalPairOperators pairClass.1 density output = 0
      rw [boundary.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
        pairClass.1 inRange]
      rfl
  simpa [inclusion, definition510Equation517PhysicalPaperRootRealizedRegularPairOperators,
    physicalRegularPairOperators] using
    (Function.Injective.tsum_eq
      (g := inclusion)
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToBroad_injective
        boundary.core.two_le_Lambda) support).symm

/-- The legacy broad exact-error branch is likewise just the zero extension
of the realized exact-error branch. -/
theorem definition510Equation517PhysicalPaperRoot_physicalErrorPairOperatorSeries_eq_realized
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.physicalErrorPairOperators
        boundary.physicalErrorPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators
        boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  let inclusion := definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad
    (N := N) (ell := i.1 + 1) (s := s)
    (parameters := parameters48.definition57ParametersAt i)
    (s_le_N := s_le_N) boundary.core.two_le_Lambda
  have support : Function.support (fun pairClass ↦
      boundary.physicalErrorPairOperators pairClass density output) ⊆
      Set.range inclusion := by
    intro pairClass nonzero
    by_cases inRange : pairClass.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) boundary.core.two_le_Lambda)
    · let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N boundary.core.two_le_Lambda :=
        ⟨pairClass.1, inRange⟩
      let error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N boundary.core.two_le_Lambda :=
        ⟨realized, pairClass.2⟩
      exact ⟨error, rfl⟩
    · exfalso
      apply nonzero
      change boundary.physicalPairOperators pairClass.1 density output = 0
      rw [boundary.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
        pairClass.1 inRange]
      rfl
  simpa [inclusion, definition510Equation517PhysicalPaperRootRealizedErrorPairOperators,
    physicalErrorPairOperators] using
    (Function.Injective.tsum_eq
      (g := inclusion)
      (definition510Equation517PhysicalPaperRootRealizedErrorPairToBroad_injective
        boundary.core.two_le_Lambda) support).symm

/-! ## Support-aware complement families -/

def definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        boundary.core.two_le_Lambda retained →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun fiber ↦
    boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators fiber.1

def definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        boundary.core.two_le_Lambda retained →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun fiber ↦
    boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators fiber.1

theorem
    definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    Definition57PointwiseSummableLinearOperatorFamily
      (boundary.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
        retained) := by
  intro density output
  exact
    (boundary.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable
      density output).subtype _

theorem
    definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    Definition57PointwiseSummableLinearOperatorFamily
      (boundary.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained) := by
  intro density output
  exact
    (boundary.definition510Equation517PhysicalPaperRootRealizedErrorPairOperators_pointwiseSummable
      density output).subtype _

/-- At a supported regular retained class, summing the broad complement
fiber is exactly summing its realized support. -/
theorem definition510Equation517PhysicalPaperRoot_regularComplementOperatorSeries_eq_realized
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          boundary.physicalRegularPairOperators retained.1)
        (definition510Equation517Physical_regularComplementPointwiseSummable
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable retained.1) =
      definition57LinearOperatorSeries
        (boundary.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained)
        (boundary.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
          retained) := by
  apply LinearMap.ext
  intro density
  funext output
  let inclusion := definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad
    boundary.core.two_le_Lambda retained
  have support : Function.support (fun fiber :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained.1 ↦
      definition510Equation517PhysicalRegularComplementOperators
        boundary.physicalRegularPairOperators retained.1 fiber density output) ⊆
      Set.range inclusion := by
    intro fiber nonzero
    by_cases inRange : fiber.1.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) boundary.core.two_le_Lambda)
    · let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N boundary.core.two_le_Lambda :=
        ⟨fiber.1.1, inRange⟩
      let regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N boundary.core.two_le_Lambda :=
        ⟨realized, fiber.1.2⟩
      let realizedFiber :
          Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
            boundary.core.two_le_Lambda retained :=
        ⟨regular, fiber.2⟩
      exact ⟨realizedFiber, rfl⟩
    · exfalso
      apply nonzero
      change boundary.physicalPairOperators fiber.1.1 density output = 0
      rw [boundary.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
        fiber.1.1 inRange]
      rfl
  simpa [inclusion,
    definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators,
    definition510Equation517PhysicalPaperRootRealizedRegularPairOperators,
    definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad,
    definition510Equation517PhysicalRegularComplementOperators,
    physicalRegularPairOperators] using
    (Function.Injective.tsum_eq
      (g := inclusion)
      (definition510Equation517PhysicalPaperRootRealizedRegularComplementToBroad_injective
        boundary.core.two_le_Lambda retained) support).symm

/-- The identical support reduction for an exact-error retained class. -/
theorem definition510Equation517PhysicalPaperRoot_errorComplementOperatorSeries_eq_realized
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalErrorComplementOperators
          boundary.physicalErrorPairOperators retained.1)
        (definition510Equation517Physical_errorComplementPointwiseSummable
          boundary.physicalErrorPairOperators
          boundary.physicalErrorPairOperators_pointwiseSummable retained.1) =
      definition57LinearOperatorSeries
        (boundary.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
          retained)
        (boundary.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators_pointwiseSummable
          retained) := by
  apply LinearMap.ext
  intro density
  funext output
  let inclusion := definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad
    boundary.core.two_le_Lambda retained
  have support : Function.support (fun fiber :
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained.1 ↦
      definition510Equation517PhysicalErrorComplementOperators
        boundary.physicalErrorPairOperators retained.1 fiber density output) ⊆
      Set.range inclusion := by
    intro fiber nonzero
    by_cases inRange : fiber.1.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) boundary.core.two_le_Lambda)
    · let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N boundary.core.two_le_Lambda :=
        ⟨fiber.1.1, inRange⟩
      let error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N boundary.core.two_le_Lambda :=
        ⟨realized, fiber.1.2⟩
      let realizedFiber :
          Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
            boundary.core.two_le_Lambda retained :=
        ⟨error, fiber.2⟩
      exact ⟨realizedFiber, rfl⟩
    · exfalso
      apply nonzero
      change boundary.physicalPairOperators fiber.1.1 density output = 0
      rw [boundary.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
        fiber.1.1 inRange]
      rfl
  simpa [inclusion,
    definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators,
    definition510Equation517PhysicalPaperRootRealizedErrorPairOperators,
    definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad,
    definition510Equation517PhysicalErrorComplementOperators,
    physicalErrorPairOperators] using
    (Function.Injective.tsum_eq
      (g := inclusion)
      (definition510Equation517PhysicalPaperRootRealizedErrorComplementToBroad_injective
        boundary.core.two_le_Lambda retained) support).symm

/-- The existing broad retained actual-error operator therefore has an exact
realized-support presentation at every supported retained class. -/
theorem definition510Equation517PhysicalPaperRoot_physicalRetainedActualErrorOperator_eq_realized
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        boundary.core.two_le_Lambda) :
    boundary.physicalRetainedActualErrorOperator retained.1 =
      definition57LinearOperatorSeries
        (boundary.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
          retained)
        (boundary.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators_pointwiseSummable
          retained) := by
  exact boundary.definition510Equation517PhysicalPaperRoot_errorComplementOperatorSeries_eq_realized
    retained

end Definition536Equation517PhysicalAmbientSourceData

namespace Definition536Equation517PhysicalAmbientSourceData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}

theorem definition510Equation517PhysicalPaperRoot_regularComplementOperatorSeries_eq_zero_of_not_supported
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (notSupported : retained ∉ Set.range
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N) source.core.two_le_Lambda)) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          source.physicalRegularPairOperators retained)
        (definition510Equation517Physical_regularComplementPointwiseSummable
          source.physicalRegularPairOperators
          source.physicalRegularPairOperators_pointwiseSummable retained) = 0 := by
  apply LinearMap.ext
  intro density
  funext output
  change (∑' fiber :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained,
      source.physicalRegularPairOperators fiber.1 density output) = 0
  rw [show (fun fiber :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained ↦
      source.physicalRegularPairOperators fiber.1 density output) = 0 by
    funext fiber
    have pairNotInRange : fiber.1.1 ∉ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda) := by
      intro pairInRange
      let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N source.core.two_le_Lambda :=
        ⟨fiber.1.1, pairInRange⟩
      let regular : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N source.core.two_le_Lambda :=
        ⟨realized, fiber.1.2⟩
      apply notSupported
      exact ⟨regular, fiber.2⟩
    change source.physicalPairOperators fiber.1.1 density output = 0
    rw [source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
      fiber.1.1 pairNotInRange]
    rfl]
  exact tsum_zero

theorem definition510Equation517PhysicalPaperRoot_physicalRetainedActualErrorOperator_eq_zero_of_not_supported
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (notSupported : retained ∉ Set.range
      (definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N) source.core.two_le_Lambda)) :
    source.physicalRetainedActualErrorOperator retained = 0 := by
  apply LinearMap.ext
  intro density
  funext output
  change (∑' fiber :
      Definition510Equation517PhysicalErrorDiscardedComplementFiber retained,
      source.physicalErrorPairOperators fiber.1 density output) = 0
  rw [show (fun fiber :
      Definition510Equation517PhysicalErrorDiscardedComplementFiber retained ↦
      source.physicalErrorPairOperators fiber.1 density output) = 0 by
    funext fiber
    have pairNotInRange : fiber.1.1 ∉ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda) := by
      intro pairInRange
      let realized :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N source.core.two_le_Lambda :=
        ⟨fiber.1.1, pairInRange⟩
      let error : Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i)
            s_le_N source.core.two_le_Lambda :=
        ⟨realized, fiber.1.2⟩
      apply notSupported
      exact ⟨error, fiber.2⟩
    change source.physicalPairOperators fiber.1.1 density output = 0
    rw [source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
      fiber.1.1 pairNotInRange]
    rfl]
  exact tsum_zero

end Definition536Equation517PhysicalAmbientSourceData

end

end Boltzmann.HardSphere
