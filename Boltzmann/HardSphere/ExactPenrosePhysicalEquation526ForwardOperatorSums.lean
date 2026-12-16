module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517Series
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardSums

/-!
# Forward operator sums for physical equation (5.26)

The total choice-independent equation-(5.26) forward map can reindex a
pointwise summable family of linear operators without being surjective onto
the broad printed pair carrier.  It is enough that the map is injective, that
the pair operator agrees with the created operator on the image, and that the
pair operator is zero off the image.

This is the operator-valued counterpart of the scalar forward-fiber theorem.
It does not prove injectivity of the forward map and does not assert pair
coverage or a global equation-(5.26) bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {X : Type*}

/-- The existing split-class operator compatibility interface implies
operator agreement on the total forward image. -/
theorem
    definition510Equation526PhysicalSplitClassOperatorCompatibility_forwardMap
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    pairOperators (definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass) =
      createdOperators createdClass := by
  let split := definition510Equation526PhysicalSelectedSplit
    two_le_Lambda createdClass
  calc
    pairOperators (definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass) =
        pairOperators
          (definition510Equation526PhysicalSplitPairProjection split) := rfl
    _ = createdOperators
        (definition510Equation526PhysicalSplitCreatedProjection split) :=
      (compatible split).symm
    _ = createdOperators createdClass := congrArg createdOperators
      (definition510Equation526PhysicalSelectedSplit_createdProjection
        two_le_Lambda createdClass)

/-- Pointwise summability transports from created classes to a pair-operator
family which agrees on the injective forward image and vanishes away from
that image.  No pair-carrier surjectivity is used. -/
theorem
    definition510Equation526PhysicalForward_pairPointwiseSummable_of_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (image_agreement : ∀ createdClass,
      pairOperators (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
        createdOperators createdClass)
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairOperators pairClass = 0) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators := by
  intro density point
  exact
    (definition510Equation526PhysicalPairTerm_summable_and_tsum_eq_of_injective
      two_le_Lambda
      (fun createdClass ↦ createdOperators createdClass density point)
      (fun pairClass ↦ pairOperators pairClass density point)
      (createdSummable density point) hinjective
      (fun createdClass ↦ congrArg
        (fun operator : Definition57LinearOperator X ↦ operator density point)
        (image_agreement createdClass))
      (fun pairClass hnotRange ↦ by
        have hzero := congrArg
          (fun operator : Definition57LinearOperator X ↦
            operator density point)
          (off_range_zero pairClass hnotRange)
        simpa using hzero)).1

/-- Exact equality of the created-class and pair-class operator series under
injective image agreement and off-image vanishing.  This is a direct
pointwise forward-fiber reindexing, not a consequence of a pair-carrier
equivalence. -/
theorem
    definition510Equation526PhysicalForward_reindexedOperatorSeries_of_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (image_agreement : ∀ createdClass,
      pairOperators (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
        createdOperators createdClass)
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairOperators pairClass = 0) :
    definition57LinearOperatorSeries createdOperators createdSummable =
      definition57LinearOperatorSeries pairOperators
        (definition510Equation526PhysicalForward_pairPointwiseSummable_of_injective
          two_le_Lambda createdOperators pairOperators createdSummable
          hinjective image_agreement off_range_zero) := by
  apply LinearMap.ext
  intro density
  funext point
  exact
    (definition510Equation526PhysicalPairTerm_summable_and_tsum_eq_of_injective
      two_le_Lambda
      (fun createdClass ↦ createdOperators createdClass density point)
      (fun pairClass ↦ pairOperators pairClass density point)
      (createdSummable density point) hinjective
      (fun createdClass ↦ congrArg
        (fun operator : Definition57LinearOperator X ↦ operator density point)
        (image_agreement createdClass))
      (fun pairClass hnotRange ↦ by
        have hzero := congrArg
          (fun operator : Definition57LinearOperator X ↦
            operator density point)
          (off_range_zero pairClass hnotRange)
        simpa using hzero)).2

/-- Pointwise summability from the established split compatibility together
with forward injectivity and explicit off-range vanishing. -/
theorem
    definition510Equation526PhysicalForward_pairPointwiseSummable_of_compatible_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairOperators pairClass = 0) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators :=
  definition510Equation526PhysicalForward_pairPointwiseSummable_of_injective
    two_le_Lambda createdOperators pairOperators createdSummable hinjective
    (definition510Equation526PhysicalSplitClassOperatorCompatibility_forwardMap
      two_le_Lambda createdOperators pairOperators compatible)
    off_range_zero

/-- Exact operator-series transport from the established split
compatibility, forward injectivity, and off-range vanishing, without broad
pair-carrier coverage. -/
theorem
    definition510Equation526PhysicalForward_reindexedOperatorSeries_of_compatible_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairOperators pairClass = 0) :
    definition57LinearOperatorSeries createdOperators createdSummable =
      definition57LinearOperatorSeries pairOperators
        (definition510Equation526PhysicalForward_pairPointwiseSummable_of_compatible_injective
          two_le_Lambda createdOperators pairOperators createdSummable
          compatible hinjective off_range_zero) :=
  definition510Equation526PhysicalForward_reindexedOperatorSeries_of_injective
    two_le_Lambda createdOperators pairOperators createdSummable hinjective
    (definition510Equation526PhysicalSplitClassOperatorCompatibility_forwardMap
      two_le_Lambda createdOperators pairOperators compatible)
    off_range_zero

end

end Boltzmann.HardSphere
