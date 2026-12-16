module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction
public import Boltzmann.HardSphere.RootedPenroseSameTargetRestrictionIndependence

/-!
# Same-target schedule and trace independence for equation (5.26)

For one raw physical equation-(5.25) source, every certified creation trace
ends at the source's same literal created target.  The intrinsic component
partition and canonical restriction naturality on that fixed target therefore
show that the strict physical equation-(5.26) pair class is independent of
the supplied chronological schedule and trace certificate.

This theorem does not yet compare distinct but physically isomorphic target
presentations.  Consequently it is a genuine cross-schedule/trace result for
one raw source, but not the full quotient-level split-naturality criterion.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Canonical equation-(5.26) pair classes from two schedules and certified
traces over the same raw physical source are equal. -/
theorem definition510Equation526PhysicalCanonicalPairClass_eq_of_sameSource
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule₁ : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (schedule₂ : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace₁ : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule₁ source.2.2.1)
    (trace₂ : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule₂ source.2.2.1) :
    (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule₁ trace₁).physicalEquation526PairClass =
      (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule₂ trace₂).physicalEquation526PairClass := by
  apply (definition510Equation526PhysicalPairClass_eq_iff
    (definition510Equation526PhysicalCanonicalSplitBoundary
      source two_le_Lambda schedule₁ trace₁).physicalEquation526Pair
    (definition510Equation526PhysicalCanonicalSplitBoundary
      source two_le_Lambda schedule₂ trace₂).physicalEquation526Pair).mpr
  exact trace₁.canonicalRestrictionPairEquivalentOfSameTarget trace₂
    (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero source.1)
    (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero source.1)

/-- Replacing either canonical restriction by any other exact realization on
its own trace leaves the same pair class across the two schedules. -/
theorem definition510Equation526PhysicalPairClass_eq_of_sameSource
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule₁ : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (schedule₂ : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace₁ : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule₁ source.2.2.1)
    (trace₂ : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule₂ source.2.2.1)
    (realization₁ : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace₁)
    (realization₂ : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace₂) :
    (definition510Equation526PhysicalSplitBoundaryOfRealization
        source two_le_Lambda schedule₁ trace₁ realization₁
      ).physicalEquation526PairClass =
      (definition510Equation526PhysicalSplitBoundaryOfRealization
        source two_le_Lambda schedule₂ trace₂ realization₂
      ).physicalEquation526PairClass := by
  calc
    (definition510Equation526PhysicalSplitBoundaryOfRealization
        source two_le_Lambda schedule₁ trace₁ realization₁
      ).physicalEquation526PairClass =
        (definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule₁ trace₁
        ).physicalEquation526PairClass :=
      (definition510Equation526PhysicalPairClass_eq_canonicalBoundary
        source two_le_Lambda schedule₁ trace₁ realization₁).symm
    _ = (definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule₂ trace₂
        ).physicalEquation526PairClass :=
      definition510Equation526PhysicalCanonicalPairClass_eq_of_sameSource
        source two_le_Lambda schedule₁ schedule₂ trace₁ trace₂
    _ = (definition510Equation526PhysicalSplitBoundaryOfRealization
          source two_le_Lambda schedule₂ trace₂ realization₂
        ).physicalEquation526PairClass :=
      definition510Equation526PhysicalPairClass_eq_canonicalBoundary
        source two_le_Lambda schedule₂ trace₂ realization₂

end

end Boltzmann.HardSphere
