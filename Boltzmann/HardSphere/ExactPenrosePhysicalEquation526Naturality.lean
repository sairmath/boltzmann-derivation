module

public import Boltzmann.Molecule.ComponentRestrictionNaturality
public import Boltzmann.HardSphere.RootedPenroseRetainedNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Criteria

/-!
# Physical naturality of the canonical equation-(5.26) split

A physical labeled-molecule isomorphism between two certified creation
targets transports their intrinsic retained/discarded component partition.
Naturality of canonical complete-component restriction then gives physical
isomorphisms of the two canonical restrictions.  The retained isomorphism
remains physical after both sides are rerooted by the printed interval
`[1,s]`.

Canonicalizing the restriction realization of each arbitrary split boundary
reduces raw split naturality to those canonical isomorphisms.  This proves
the forward choice-independence condition for fixed `N`, `ell`, `s`, and
physical parameters.  No reverse recombination faithfulness or pair
coverage statement is made here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell s Lambda : ℕ}
  {base₁ base₂ : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F₁ : Definition510SelectionForest base₁ s_le_N Lambda}
  {F₂ : Definition510SelectionForest base₂ s_le_N Lambda}
  {schedule₁ : Definition510OverlapSchedule base₁ F₁.1}
  {schedule₂ : Definition510OverlapSchedule base₂ F₂.1}
  {target₁ target₂ : LabeledMolecule}

/-- Canonical retained restrictions commute with a physical isomorphism of
creation targets, including the common external rerooting by `[1,s]`. -/
def canonicalRetainedWithExternalRootsPhysicalIsoOfTargetIso
    (trace₁ : Definition510CreationTrace base₁ F₁.1 schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ F₂.1 schedule₂ target₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂) :
    PhysicalLabeledMoleculeIso
      (definition57RerootLabeledMolecule
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          target₁ (trace₁.targetRetainedComponents s_le_N))
        (Finset.Icc 1 s))
      (definition57RerootLabeledMolecule
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          target₂ (trace₂.targetRetainedComponents s_le_N))
        (Finset.Icc 1 s)) :=
  definition57RerootPhysicalLabeledMoleculeIso
    (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq
      (trace₁.targetRetainedComponents s_le_N)
      (trace₂.targetRetainedComponents s_le_N)
      (trace₁.targetRetainedComponents_map_eq trace₂ s_le_N s_le_N iso))
    (Finset.Icc 1 s)

/-- Canonical discarded restrictions commute with the same physical
isomorphism of creation targets. -/
def canonicalDiscardedPhysicalIsoOfTargetIso
    (trace₁ : Definition510CreationTrace base₁ F₁.1 schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ F₂.1 schedule₂ target₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂) :
    PhysicalLabeledMoleculeIso
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target₁ (trace₁.targetDiscardedComponents s_le_N))
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        target₂ (trace₂.targetDiscardedComponents s_le_N)) :=
  iso.canonicalComponentRestrictionPhysicalIsoOfMapEq
    (trace₁.targetDiscardedComponents s_le_N)
    (trace₂.targetDiscardedComponents s_le_N)
    (trace₁.targetDiscardedComponents_map_eq trace₂ s_le_N s_le_N iso)

end Definition510CreationTrace

/-- Canonical equation-(5.26) pairs are componentwise physically equivalent
whenever their supplied creation targets are physically isomorphic. -/
theorem definition510Equation526PhysicalCanonicalPairEquivalent_of_targetIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (firstSource secondSource :
      Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N)
    (firstTwoLeLambda secondTwoLeLambda : 2 ≤ parameters.Lambda)
    (firstSchedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase firstSource.1)
      firstSource.2.1.1)
    (secondSchedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase secondSource.1)
      secondSource.2.1.1)
    (firstTrace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase firstSource.1)
      firstSource.2.1.1 firstSchedule firstSource.2.2.1)
    (secondTrace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase secondSource.1)
      secondSource.2.1.1 secondSchedule secondSource.2.2.1)
    (targetIso : PhysicalLabeledMoleculeIso
      (definition510Equation525PhysicalForget firstSource).1
      (definition510Equation525PhysicalForget secondSource).1) :
    Definition510Equation526PhysicalPairEquivalent
      (definition510Equation526PhysicalCanonicalSplitBoundary
        firstSource firstTwoLeLambda firstSchedule firstTrace
      ).physicalEquation526Pair
      (definition510Equation526PhysicalCanonicalSplitBoundary
        secondSource secondTwoLeLambda secondSchedule secondTrace
      ).physicalEquation526Pair := by
  constructor
  · refine ⟨?_⟩
    change PhysicalLabeledMoleculeIso
      (definition57RerootLabeledMolecule
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          firstSource.2.2.1
          (firstTrace.targetRetainedComponents s_le_N))
        (Finset.Icc 1 s))
      (definition57RerootLabeledMolecule
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          secondSource.2.2.1
          (secondTrace.targetRetainedComponents s_le_N))
        (Finset.Icc 1 s))
    exact firstTrace.canonicalRetainedWithExternalRootsPhysicalIsoOfTargetIso
      secondTrace targetIso
  · refine ⟨?_⟩
    change PhysicalLabeledMoleculeIso
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        firstSource.2.2.1
        (firstTrace.targetDiscardedComponents s_le_N))
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        secondSource.2.2.1
        (secondTrace.targetDiscardedComponents s_le_N))
    exact firstTrace.canonicalDiscardedPhysicalIsoOfTargetIso
      secondTrace targetIso

/-- Arbitrary physical split boundaries with physically isomorphic forgotten
creation targets produce componentwise physically equivalent printed pairs.
Each supplied restriction realization is compared with the canonical
restriction on its own trace, and canonical restriction naturality supplies
the middle isomorphism. -/
theorem definition510Equation526PhysicalPairEquivalent_of_targetIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (targetIso : PhysicalLabeledMoleculeIso
      (definition510Equation525PhysicalForget first.source).1
      (definition510Equation525PhysicalForget second.source).1) :
    Definition510Equation526PhysicalPairEquivalent
      first.physicalEquation526Pair second.physicalEquation526Pair := by
  let firstCanonical :=
    definition510Equation526PhysicalCanonicalSplitBoundary
      first.source first.two_le_Lambda first.schedule first.trace
  let secondCanonical :=
    definition510Equation526PhysicalCanonicalSplitBoundary
      second.source second.two_le_Lambda second.schedule second.trace
  have hcanonical : Definition510Equation526PhysicalPairEquivalent
      firstCanonical.physicalEquation526Pair
      secondCanonical.physicalEquation526Pair := by
    simpa only [firstCanonical, secondCanonical] using
      definition510Equation526PhysicalCanonicalPairEquivalent_of_targetIso
        first.source second.source first.two_le_Lambda second.two_le_Lambda
        first.schedule second.schedule first.trace second.trace targetIso
  rcases hcanonical with
    ⟨⟨canonicalRetainedIso⟩, ⟨canonicalDiscardedIso⟩⟩
  constructor
  · refine ⟨?_⟩
    exact
      (first.realization.retainedWithExternalRootsPhysicalIso
        firstCanonical.realization).trans
          (canonicalRetainedIso.trans
            (secondCanonical.realization.retainedWithExternalRootsPhysicalIso
              second.realization))
  · refine ⟨?_⟩
    exact
      (first.realization.discardedPhysicalIso
        firstCanonical.realization).trans
          (canonicalDiscardedIso.trans
            (secondCanonical.realization.discardedPhysicalIso
              second.realization))

/-- Equivalent forgotten creation targets of arbitrary physical split
boundaries give physically equivalent printed pairs. -/
theorem definition510Equation526PhysicalPairEquivalent_of_targetEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (htarget : PhysicalLabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first.source).1
      (definition510Equation525PhysicalForget second.source).1) :
    Definition510Equation526PhysicalPairEquivalent
      first.physicalEquation526Pair second.physicalEquation526Pair := by
  rcases htarget with ⟨targetIso⟩
  exact definition510Equation526PhysicalPairEquivalent_of_targetIso
    first second targetIso

/-- The raw forward split-naturality criterion is inhabited for fixed
physical parameters.  This is only the implication from target equivalence
to printed-pair equivalence. -/
theorem definition510Equation526PhysicalRawSplitNaturality
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalRawSplitNaturalityCriterion
      N ell s parameters s_le_N := by
  intro first second htarget
  exact definition510Equation526PhysicalPairEquivalent_of_targetEquivalent
    first second htarget

/-- Quotient-level choice independence follows from the inhabited raw
split-naturality criterion. -/
theorem definition510Equation526PhysicalSplit_choice_independent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    ∀ first second : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitCreatedProjection first =
          definition510Equation526PhysicalSplitCreatedProjection second →
        definition510Equation526PhysicalSplitPairProjection first =
          definition510Equation526PhysicalSplitPairProjection second :=
  definition510Equation526PhysicalRawSplitNaturalityCriterion_iff_choice_independent
    |>.mp definition510Equation526PhysicalRawSplitNaturality

end

end Boltzmann.HardSphere
