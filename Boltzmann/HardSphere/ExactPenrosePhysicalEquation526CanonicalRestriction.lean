module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526BijectionBoundary
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.ComponentRestrictionWellFormed

/-!
# Canonical fixed-trace physical split for equation (5.26)

For one physical equation-(5.25) source, one explicit overlap schedule, and
one certified creation trace, this file constructs the physical split
boundary using the canonical retained and discarded complete-component
restrictions.  It first exposes an audit interface whose only structural
inputs are the two exact oriented line-path certificates, then discharges
those inputs with the unconditional complete-component inheritance theorem.
The initial-link partition follows from the physical base's no-initial-link
condition and its preservation along the supplied trace.

This construction is deliberately local to the supplied schedule and trace.
It does not prove that a schedule or trace exists, compare different traces,
cover either quotient carrier, or establish the global equation-(5.26)
bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Construct the exact physical equation-(5.26) split boundary from the two
remaining canonical line-path certificates.

The target carriers, fields, labels, and component partition are canonical.
The schedule and creation trace remain explicit because the raw physical
equation-(5.25) source stores creation only propositionally. -/
def definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetDiscardedComponents s_le_N)) :
    Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N :=
  definition510Equation526PhysicalSplitBoundaryOfRealization
    source two_le_Lambda schedule trace
      (trace.retainedDiscardedRestrictionRealizationOfCanonicalRestrictionsOfNoLinks
        ((ComponentRestrictionConstruction.canonicalRestrictionWellFormed_iff_linePathWellFormed
            source.2.2.1.wellFormed
            (trace.targetRetainedComponents s_le_N)).mpr hretained)
        ((ComponentRestrictionConstruction.canonicalRestrictionWellFormed_iff_linePathWellFormed
            source.2.2.1.wellFormed
            (trace.targetDiscardedComponents s_le_N)).mpr hdiscarded)
        (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
          source.1))

/-- Premise-free canonical retained/discarded restriction boundary for one
explicit physical source, schedule, and creation trace.

The component-restriction line-path certificates are now inherited
unconditionally from source well-formedness.  The schedule and trace remain
arguments: this theorem is not a choice-independent global equation-(5.26)
map. -/
def definition510Equation526PhysicalCanonicalSplitBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N :=
  definition510Equation526PhysicalSplitBoundaryOfRealization
    source two_le_Lambda schedule trace
      (trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
          source.1))

@[simp]
theorem definition510Equation526PhysicalCanonicalSplitBoundary_source
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    (definition510Equation526PhysicalCanonicalSplitBoundary
      source two_le_Lambda schedule trace).source = source :=
  rfl

@[simp]
theorem definition510Equation526PhysicalCanonicalSplitBoundary_trace
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    (definition510Equation526PhysicalCanonicalSplitBoundary
      source two_le_Lambda schedule trace).trace = trace :=
  rfl

@[simp]
theorem definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions_source
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetDiscardedComponents s_le_N)) :
    (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
      source two_le_Lambda schedule trace hretained hdiscarded).source =
        source :=
  rfl

@[simp]
theorem definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions_trace
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetDiscardedComponents s_le_N)) :
    (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
      source two_le_Lambda schedule trace hretained hdiscarded).trace = trace :=
  rfl

/-- The canonical boundary is an explicit witness to the physical split
relation between its forgotten created class and its printed pair class. -/
theorem definition510Equation526PhysicalSplitRelation_ofCanonicalRestrictions
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetDiscardedComponents s_le_N)) :
    Definition510Equation526PhysicalSplitRelation
      (definition510Equation526PhysicalSplitCreatedProjection
        (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
          source two_le_Lambda schedule trace hretained hdiscarded))
      (definition510Equation526PhysicalSplitPairProjection
        (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
          source two_le_Lambda schedule trace hretained hdiscarded)) :=
  definition510Equation526PhysicalSplitRelation_of_boundary _

/-- The premise-free canonical boundary witnesses the fixed-trace physical
split relation. -/
theorem definition510Equation526PhysicalSplitRelation_ofCanonicalBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition510Equation526PhysicalSplitRelation
      (definition510Equation526PhysicalSplitCreatedProjection
        (definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule trace))
      (definition510Equation526PhysicalSplitPairProjection
        (definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule trace)) :=
  definition510Equation526PhysicalSplitRelation_of_boundary _

/-- For the same physical source, schedule, and certified creation trace, the
canonical restriction boundary produces the same physical pair class as any
other exact retained/discarded restriction realization.

This is fixed-trace restriction-choice independence.  It does not compare
different schedules or creation traces. -/
theorem definition510Equation526PhysicalPairClass_eq_canonicalRestrictions
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (hretained :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetRetainedComponents s_le_N))
    (hdiscarded :
      ComponentRestrictionConstruction.CanonicalRestrictionLinePathWellFormed
        source.2.2.1.wellFormed
        (trace.targetDiscardedComponents s_le_N))
    (realization : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace) :
    Definition510Equation525526PhysicalSplitBoundary.physicalEquation526PairClass
        (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
          source two_le_Lambda schedule trace hretained hdiscarded) =
      Definition510Equation525526PhysicalSplitBoundary.physicalEquation526PairClass
        (definition510Equation526PhysicalSplitBoundaryOfRealization
          source two_le_Lambda schedule trace realization) :=
  definition510Equation526PhysicalPairClass_eq_of_commonTrace
    source two_le_Lambda schedule trace
      (definition510Equation526PhysicalSplitBoundaryOfCanonicalRestrictions
        source two_le_Lambda schedule trace hretained hdiscarded).realization
      realization

/-- The premise-free canonical split has the same physical pair class as any
other exact restriction realization over the same schedule and trace. -/
theorem definition510Equation526PhysicalPairClass_eq_canonicalBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (realization : Definition510RetainedDiscardedRestrictionRealization
      source.2.1 trace) :
    Definition510Equation525526PhysicalSplitBoundary.physicalEquation526PairClass
        (definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule trace) =
      Definition510Equation525526PhysicalSplitBoundary.physicalEquation526PairClass
        (definition510Equation526PhysicalSplitBoundaryOfRealization
          source two_le_Lambda schedule trace realization) :=
  definition510Equation526PhysicalPairClass_eq_of_commonTrace
    source two_le_Lambda schedule trace
      (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule trace).realization
      realization

end


end Boltzmann.HardSphere
