module

public import Boltzmann.HardSphere.Section5ActualRegularErrorPairSum

/-!
# The actual pair regimes are exactly the printed regular/error regimes

The existing physical forward map identifies the canonical actual split
with its original pair class. The original Penrose regime and the retained
Definition-5.7 predicates coincide, so the actual operator decomposition
uses precisely the printed regular and error carriers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The actual original small-component condition is equivalent to the
retained molecule's physical Definition-5.7 regular predicate. -/
theorem sourceRootComponentsSmall_iff_retainedRegular
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1 ↔
      Definition57PhysicalExactIsFRepresentative parameters ell s split.realization.retainedWithExternalRoots := by
  constructor
  · intro small
    exact ⟨split.realization.retainedWithExternalRoots_isFRepresentative split.two_le_Lambda
      split.base_allComponentsBounded small, split.retainedWithExternalRoots_linkCount_eq_zero⟩
  · intro regular
    cases definition510SelectionForestRegime (retainedBaseOriginal split) s_le_N
        parameters.Lambda split.two_le_Lambda split.source.2.1 with
    | case1 small => exact small
    | case2 boundary =>
        exact (definition57PhysicalExactIsFRepresentative_not_isFErrorRepresentative parameters ell s
          split.realization.retainedWithExternalRoots regular
          ⟨split.realization.retainedWithExternalRoots_isFErrorRepresentative split.two_le_Lambda
            split.base_allComponentsBounded boundary, split.retainedWithExternalRoots_linkCount_eq_zero⟩).elim

variable (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)

/-- The canonical source factorization lies over the same original pair class. -/
theorem actualRealizedPairSplit_pairProjection :
    definition510Equation526PhysicalSplitPairProjection (actualRealizedPairSplit two pair) = pair.1.1 := by
  have forward := congrArg
    (fun result : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two => result.1.1)
    ((fullCreatedPaperPairEquiv two).apply_symm_apply pair)
  change definition510Equation526PhysicalForwardMap two ((fullCreatedPaperPairEquiv two).symm pair).1 = pair.1.1 at forward
  have projection := definition510Equation526PhysicalForwardMap_createdProjection two (actualRealizedPairSplit two pair)
  rw [actualRealizedPairSplit_createdProjection two pair] at projection
  exact projection.symm.trans forward

/-- Regularity in the actual operator sum is the printed regular pair predicate. -/
theorem actualRealizedPairIsRegular_iff_printed :
    actualRealizedPairIsRegular two pair ↔ Definition510Equation526PhysicalPairClassIsRegular pair.1.1 := by
  rw [← actualRealizedPairSplit_pairProjection two pair]
  change _ ↔ Definition57PhysicalExactIsFRepresentative parameters ell s
    (actualRealizedPairSplit two pair).realization.retainedWithExternalRoots
  exact sourceRootComponentsSmall_iff_retainedRegular (actualRealizedPairSplit two pair)

/-- Its complementary case is precisely the printed error pair predicate. -/
theorem actualRealizedPairIsError_iff_printed :
    ¬ actualRealizedPairIsRegular two pair ↔ Definition510Equation526PhysicalPairClassIsError pair.1.1 := by
  rw [actualRealizedPairIsRegular_iff_printed two pair]
  constructor
  · intro irregular
    exact (definition510Equation526PhysicalPairClass_regular_or_error pair.1.1).resolve_left irregular
  · intro error regular
    exact definition510Equation526PhysicalPairClass_not_regular_and_error pair.1.1 ⟨regular, error⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
