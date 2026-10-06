module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction
public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader

/-!
# Actual Definition-5.14 owners of realized Penrose graph components

Locked source: Proposition 5.10, printed pages 42--47; Definition 5.14 and
Remark 5.15 on printed page 49; Proposition 5.16 proof part 2 on printed
pages 51--52, including Figure 10. The original graph component is transported through
the ACTUAL creation trace and the ACTUAL retained complete-component
restriction. Its owner is the residual or single-root slot of the genuinely
regular retained molecule. No component alignment is supplied as a premise.

The general interface consumes an existing fully realized physical split,
not the weaker equation-(5.29) retained boundary. The final constructor
instantiates it on the existing canonical split of a physical source and
certified trace: no restriction-existence or initial-link premise is added.
Components discarded before the retained molecule exists receive the neutral
tag `none`; this does NOT identify them with actual residual components.

The endpoint reader keeps the literal retained deleted cluster and its
actual trace preimage in the original base. It neither constructs nor
assumes the separate possible-overlap edge-position/pair adapter, and it
asserts no operator factorization or Case-2 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The unique actual Definition-5.14 slot owning a complete component. -/
def definition514ActualComponentOwner
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (component : M.1.data.incidence.MoleculeComponent) :
    Option (Definition514SingleRoot M Hprev) :=
  Classical.choose (definition514ActualComponentSet_owner_exists M Hprev component)

/-- The chosen slot is characterized by literal component membership;
uniqueness is proved by the existing canonical component partition. -/
theorem definition514ActualComponentOwner_eq_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (component : M.1.data.incidence.MoleculeComponent)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition514ActualComponentOwner M Hprev component = part ↔
      component ∈ definition514ActualComponentSet M Hprev part := by
  have member : component ∈ definition514ActualComponentSet M Hprev
      (definition514ActualComponentOwner M Hprev component) :=
    Classical.choose_spec
      (definition514ActualComponentSet_owner_exists M Hprev component)
  constructor
  · intro equal
    rwa [← equal]
  · intro inPart
    exact definition514ActualComponentSet_owner_unique M Hprev member inPart

namespace Definition510Equation525526PhysicalSplitBoundary

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The actual retained rerooted molecule is regular by the proved Case-1
classification; its Definition-5.14 qualification is not a new premise. -/
def retainedOwnerMolecule
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1) :
    Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s) :=
  ⟨boundary.realization.retainedWithExternalRoots,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell s _).mpr
      (boundary.realization.retainedWithExternalRoots_isFRepresentative
        boundary.two_le_Lambda boundary.base_allComponentsBounded regular)⟩

/-- Owner of an ORIGINAL graph component, through its actual created
component and the actual retained-component inverse. Rootless components
discarded at the Penrose split receive only a neutral `none` tag. -/
def actualGraphComponentOwner
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (component : ((definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N).graphAt
      boundary.source.2.1.1).Component) :
    Option (Definition514SingleRoot (boundary.retainedOwnerMolecule regular) Hprev) := by
  classical
  let targetComponent :=
    (boundary.trace.targetComponentEquivRootedGraphComponent s_le_N).symm component
  exact if retained : targetComponent ∈ boundary.trace.targetRetainedComponents s_le_N then
    definition514ActualComponentOwner (boundary.retainedOwnerMolecule regular) Hprev
      (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent.symm
        ⟨targetComponent, retained⟩)
    else none

/-- Reading a genuine retained component through the original graph gives
its SAME actual Definition-5.14 owner. -/
theorem actualGraphComponentOwner_retainedComponent
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (component : (boundary.retainedOwnerMolecule regular).1.data.incidence.MoleculeComponent) :
    boundary.actualGraphComponentOwner regular Hprev
        (boundary.trace.targetComponentEquivRootedGraphComponent s_le_N
          (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
            component).1) =
      definition514ActualComponentOwner (boundary.retainedOwnerMolecule regular)
        Hprev component := by
  classical
  unfold actualGraphComponentOwner
  dsimp only
  rw [Equiv.symm_apply_apply]
  rw [dite_eq_left (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
    component).2]
  exact congrArg
    (definition514ActualComponentOwner (boundary.retainedOwnerMolecule regular) Hprev)
    (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent.symm_apply_apply
      component)

/-- Exact original-component ownership iff the literal retained component
belongs to the specified actual residual/single-root component set. -/
theorem actualGraphComponentOwner_retainedComponent_eq_iff
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (component : (boundary.retainedOwnerMolecule regular).1.data.incidence.MoleculeComponent)
    (part : Option (Definition514SingleRoot (boundary.retainedOwnerMolecule regular) Hprev)) :
    boundary.actualGraphComponentOwner regular Hprev
        (boundary.trace.targetComponentEquivRootedGraphComponent s_le_N
          (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
            component).1) = part ↔
      component ∈ definition514ActualComponentSet
        (boundary.retainedOwnerMolecule regular) Hprev part := by
  rw [boundary.actualGraphComponentOwner_retainedComponent regular Hprev]
  exact definition514ActualComponentOwner_eq_iff
    (boundary.retainedOwnerMolecule regular) Hprev component part

/-- A genuinely unretained created component receives a neutral tag. This
does not assert that the nonexistent retained preimage is residual. -/
theorem actualGraphComponentOwner_eq_none_of_not_retained
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (component : ((definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N).graphAt
      boundary.source.2.1.1).Component)
    (notRetained :
      (boundary.trace.targetComponentEquivRootedGraphComponent s_le_N).symm component ∉
        boundary.trace.targetRetainedComponents s_le_N) :
    boundary.actualGraphComponentOwner regular Hprev component = none := by
  classical
  exact dite_eq_right notRetained

/-- Literal endpoint-cluster ownership: decode the SAME retained cluster
through the restriction and creation trace, not a cardinality equivalence. -/
theorem actualGraphComponentOwner_retainedCluster_eq_iff
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (cluster : Definition57ExactCluster (boundary.retainedOwnerMolecule regular).1)
    (part : Option (Definition514SingleRoot (boundary.retainedOwnerMolecule regular) Hprev)) :
    boundary.actualGraphComponentOwner regular Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N).graphAt
          boundary.source.2.1.1).componentOf
            (boundary.trace.baseClusterEquivTargetDeletedCluster.symm
              (boundary.realization.retainedClusterEquivTargetRetainedCluster cluster).1)) = part ↔
      definition57ExactComponentOfCluster (boundary.retainedOwnerMolecule regular).1 cluster ∈
        definition514ActualComponentSet (boundary.retainedOwnerMolecule regular) Hprev part := by
  have componentMap :
      (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        (definition57ExactComponentOfCluster (boundary.retainedOwnerMolecule regular).1
          cluster)).1 =
      definition57ExactComponentOfCluster boundary.source.2.2.1
        (boundary.realization.retainedClusterEquivTargetRetainedCluster cluster).1 :=
    boundary.realization.retainedRestriction.moleculeComponentEquivSelectedSource_deletedCluster
      cluster
  have graphMap := boundary.trace.targetComponentEquivRootedGraphComponent_componentOfCluster
    s_le_N (boundary.realization.retainedClusterEquivTargetRetainedCluster cluster).1
  rw [← componentMap] at graphMap
  rw [← graphMap]
  exact boundary.actualGraphComponentOwner_retainedComponent_eq_iff regular Hprev
    (definition57ExactComponentOfCluster (boundary.retainedOwnerMolecule regular).1 cluster) part

/-- Literal particle-line ownership under the SAME retained restriction
and cumulative creation trace. This includes lines carrying no atoms. -/
theorem actualGraphComponentOwner_retainedLine_eq_iff
    (boundary : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda boundary.source.2.1.1)
    (Hprev : Finset ℕ)
    (line : (boundary.retainedOwnerMolecule regular).1.data.incidence.Line)
    (part : Option (Definition514SingleRoot (boundary.retainedOwnerMolecule regular) Hprev)) :
    boundary.actualGraphComponentOwner regular Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase boundary.source.1) s_le_N).graphAt
          boundary.source.2.1.1).componentOf
            ((definition510Equation525PhysicalUnderlyingBase boundary.source.1).1.data.incidence.moleculeComponentOfLine
                (definition510Equation525PhysicalUnderlyingBase boundary.source.1).1.wellFormed.lineEndWellFormed
                (boundary.trace.chain.lineToStartEquiv
                  (boundary.realization.retainedRestriction.lineEquiv.symm line).1))) = part ↔
      definition57ExactComponentOfLine (boundary.retainedOwnerMolecule regular).1 line ∈
        definition514ActualComponentSet (boundary.retainedOwnerMolecule regular) Hprev part := by
  have componentMap :
      (boundary.realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        (definition57ExactComponentOfLine (boundary.retainedOwnerMolecule regular).1
          line)).1 =
      definition57ExactComponentOfLine boundary.source.2.2.1
        (boundary.realization.retainedRestriction.lineEquiv.symm line).1 :=
    boundary.realization.retainedRestriction.moleculeComponentEquivSelectedSource_moleculeComponentOfLine
      line
  have graphMap := boundary.trace.targetComponentEquivRootedGraphComponent_componentOfLine
    s_le_N (boundary.realization.retainedRestriction.lineEquiv.symm line).1
  rw [← componentMap] at graphMap
  rw [← graphMap]
  exact boundary.actualGraphComponentOwner_retainedComponent_eq_iff regular Hprev
    (definition57ExactComponentOfLine (boundary.retainedOwnerMolecule regular).1 line) part

end Definition510Equation525526PhysicalSplitBoundary

/-- Actual canonical source consumer. The physical source already proves
its base has no initial links, and the existing canonical split constructs
both well-formed restrictions. Only the genuine trace and Case-1 numerical
conditions remain; no split boundary or owner alignment is assumed. -/
def definition510CanonicalGraphComponentOwner
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1) source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (regular : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda source.2.1.1)
    (Hprev : Finset ℕ) :
    ((definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase source.1) s_le_N).graphAt
      source.2.1.1).Component →
      Option (Definition514SingleRoot
        ((definition510Equation526PhysicalCanonicalSplitBoundary
          source two_le_Lambda schedule trace).retainedOwnerMolecule regular) Hprev) :=
  (definition510Equation526PhysicalCanonicalSplitBoundary source two_le_Lambda schedule trace).actualGraphComponentOwner
    regular Hprev

end

end Boltzmann.HardSphere
