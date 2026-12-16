module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction
public import Boltzmann.HardSphere.RootedPenroseAllLinesRootTransport
public import Boltzmann.HardSphere.SingleLayerRerootingRecovery

/-!
# Conditional all-root recovery for physical equation (5.26)

Rerooting the retained coordinate by the external interval `[1,s]` normally
forgets the previous finish markers of its other particle lines.  This file
isolates the exact sufficient normalization under which that information can
be recovered: every line of the underlying base labeled molecule is already
a root.

The normalization is an explicit predicate on a supplied raw physical
equation-(5.25) source.  It propagates through every supplied creation trace
and both canonical complete-component restrictions.  In the single physical
layer, rerooting the printed retained coordinate by its full label set then
recovers the original canonical retained restriction up to a complete
physical-label-preserving isomorphism.

No raw physical source is asserted to satisfy the normalization, and no
inhabitance or full pair-faithfulness claim is made.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A raw physical equation-(5.25) source is all-root normalized when every
line of its underlying base labeled molecule is already a root. -/
def Definition510Equation525PhysicalSourceAllLinesRoot
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) : Prop :=
  Definition57AllLinesRoot
    (definition510BaseLabeledMolecule
      (definition510Equation525PhysicalUnderlyingBase source.1))

/-- Every supplied creation trace from an all-root-normalized raw physical
source has an all-lines-root literal target. -/
theorem definition510Equation525PhysicalSource_traceTarget_allLinesRoot
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (hsource : Definition510Equation525PhysicalSourceAllLinesRoot source)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition57AllLinesRoot source.2.2.1 := by
  apply (trace.target_allLinesRoot_iff_base).mpr
  exact hsource

/-- Under the explicit source normalization, the canonical retained
complete-component restriction is all-lines-root before external rerooting. -/
theorem definition510Equation526CanonicalRetained_allLinesRoot
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (hsource : Definition510Equation525PhysicalSourceAllLinesRoot source)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition57AllLinesRoot
      (trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
          source.1)).retained := by
  let realization :=
    trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
      (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
        source.1)
  apply definition57AllLinesRoot_of_componentRestrictionRealization
    source.2.2.1 realization.retained
    (trace.targetRetainedComponents s_le_N)
    realization.retainedRestriction
  exact definition510Equation525PhysicalSource_traceTarget_allLinesRoot
    source hsource schedule trace

/-- Under the same source normalization, the canonical discarded
complete-component restriction is all-lines-root. -/
theorem definition510Equation526CanonicalDiscarded_allLinesRoot
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (hsource : Definition510Equation525PhysicalSourceAllLinesRoot source)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition57AllLinesRoot
      (trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
          source.1)).discarded := by
  let realization :=
    trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
      (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
        source.1)
  apply definition57AllLinesRoot_of_componentRestrictionRealization
    source.2.2.1 realization.discarded
    (trace.targetDiscardedComponents s_le_N)
    realization.discardedRestriction
  exact definition510Equation525PhysicalSource_traceTarget_allLinesRoot
    source hsource schedule trace

/-- Once a full-label reroot has overwritten every finish marker, a prior
rerooting step is definitionally irrelevant to the resulting physical
labeled-molecule structure. -/
def definition57PhysicalLabeledMoleculeIsoRerootByLabelSetAfterReroot
    (M : LabeledMolecule) (rootLabels : Finset ℕ) :
    PhysicalLabeledMoleculeIso
      (definition57RerootLabeledMolecule M M.labels.labelSet)
      (definition57RerootLabeledMolecule
        (definition57RerootLabeledMolecule M rootLabels)
        (definition57RerootLabeledMolecule M rootLabels).labels.labelSet) := by
  change PhysicalLabeledMoleculeIso
    (definition57RerootLabeledMolecule M M.labels.labelSet)
    (definition57RerootLabeledMolecule M M.labels.labelSet)
  exact PhysicalLabeledMoleculeIso.refl _

/-- Under the explicit all-root source normalization, the original
canonical retained restriction is physically isomorphic to the result of
rerooting the printed retained coordinate by its complete physical label
set.  This is the exact one-layer recovery boundary; it does not identify
the complete equation-(5.26) pair with its equation-(5.25) source. -/
def definition510Equation526CanonicalRetainedPhysicalIsoFullLabelRecovery
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (hsource : Definition510Equation525PhysicalSourceAllLinesRoot source)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    let realization :=
      trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
        (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
          source.1)
    PhysicalLabeledMoleculeIso realization.retained
      (definition57RerootLabeledMolecule
        realization.retainedWithExternalRoots
        realization.retainedWithExternalRoots.labels.labelSet) := by
  dsimp only
  let realization :=
    trace.retainedDiscardedRestrictionRealizationOfCanonicalComponentsOfNoLinks
      (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
        source.1)
  have hallRoot : Definition57AllLinesRoot realization.retained := by
    simpa only [realization] using
      definition510Equation526CanonicalRetained_allLinesRoot
        source hsource schedule trace
  have hsingle : Definition57IsSingleLayerAt ell realization.retained :=
    realization.retained_isSingleLayerAt
  exact
    (definition57PhysicalLabeledMoleculeIsoRerootByLabelSet
      realization.retained hsingle hallRoot).trans
        (by
          simpa only
            [Definition510RetainedDiscardedRestrictionRealization.retainedWithExternalRoots]
            using
            definition57PhysicalLabeledMoleculeIsoRerootByLabelSetAfterReroot
              realization.retained (Finset.Icc 1 s))

end

end Boltzmann.HardSphere
