module

public import Boltzmann.HardSphere.Section5PhysicalSplitAllowedPrimePair
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# The retained equation-(5.29) boundary of an actual physical split

The complete unordered edge pair of every actual retained O-atom reads
back to its original selected forest edge through the actual restriction
and creation trace. Together with the previously constructed original
allowed-prime pair, this supplies the geometry of the existing retained
equation-(5.29) boundary. Its stored reconstruction family and dynamic data,
including event-conditional interaction contexts, remain explicit inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

namespace Definition510Equation525526PhysicalSplitBoundary

private theorem retainedBoundary_creationChain_deletionEdgeMap
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (isC : start.data.IsCMolecule) :
    definition57AllODeletionEdgeMap (chain.toAllODeletion isC) =
      chain.edgeToStart := by
  funext edge
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change definition57AllODeletionEdgeMap (prior.toAllODeletion isC)
          (created.creation.edgeMap edge) =
        prior.edgeToStart (created.creation.edgeMap edge)
      exact ih (created.creation.edgeMap edge)

private theorem retainedBoundary_fullSegment_edgeReader
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target)
    (segment : target.data.incidence.CSkeletonEdge)
    {edge : target.data.incidence.Edge} (member : edge ∈ segment.1) :
    base.1.isCMolecule.cSkeletonEdgeEquivEdge
        (trace.allODeletion.cSkeletonEdgeEquiv segment) = trace.edgeToBase edge := by
  have imageMem := definition57AllODeletion_mem_cSkeletonEdgeEquiv
    trace.allODeletion segment member
  have edgeMap : definition57AllODeletionEdgeMap trace.allODeletion =
      trace.edgeToBase :=
    retainedBoundary_creationChain_deletionEdgeMap trace.chain base.1.isCMolecule
  rw [edgeMap] at imageMem
  apply (base.1.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
  exact base.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    (trace.allODeletion.cSkeletonEdgeEquiv segment)
    (base.1.isCMolecule.cSkeletonEdgeRepresentative_mem _) imageMem

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s split.realization.retainedWithExternalRoots)

private def retainedBoundary_fullTargetOneLayer : Definition57OneLayerMolecule ell where
  molecule := split.source.2.2.1
  layer_positive := regular.1.1.1
  lowestLayer_eq := split.trace.target_isSingleLayerAt.1
  highestLayer_eq := split.trace.target_isSingleLayerAt.2

private def retainedBoundary_rawRetainedOneLayer : Definition57OneLayerMolecule ell where
  molecule := split.realization.retained
  layer_positive := regular.1.1.1
  lowestLayer_eq := split.realization.retained_isSingleLayerAt.1
  highestLayer_eq := split.realization.retained_isSingleLayerAt.2

private theorem retainedBoundary_fullOAtom_source_pair
    (atom : (retainedBoundary_fullTargetOneLayer split regular).molecule.data.incidence.OAtom) :
    Sym2.map
        (fun endpoint : Definition57ExactClusterEdge
            (retainedBoundary_fullTargetOneLayer split regular) =>
          (definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge
            (split.trace.allODeletion.cSkeletonEdgeEquiv endpoint.2.1))
        (definition57ExactOAtomClusterEdgePair
          (retainedBoundary_fullTargetOneLayer split regular)
          ((retainedBoundary_fullTargetOneLayer split regular).layerOAtom atom)) =
      Sym2.mk
        (split.trace.canonicalTargetOAtomEquivSet atom).1.firstEdge
        (split.trace.canonicalTargetOAtomEquivSet atom).1.secondEdge := by
  let ports := split.source.2.2.1.data.incidence.bottomPortPair
    split.source.2.2.1.wellFormed.atomsHaveTwoBottomPorts atom.1
  rw [definition57ExactOAtomClusterEdgePair_eq_pair
    (retainedBoundary_fullTargetOneLayer split regular)
    ((retainedBoundary_fullTargetOneLayer split regular).layerOAtom atom) ports,
    Sym2.map_mk]
  change Sym2.mk
      ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge
        (split.trace.allODeletion.cSkeletonEdgeEquiv
          (split.source.2.2.1.data.incidence.maximalOvSegmentOf
            (split.source.2.2.1.data.incidence.portEdge ports.first))))
      ((definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge
        (split.trace.allODeletion.cSkeletonEdgeEquiv
          (split.source.2.2.1.data.incidence.maximalOvSegmentOf
            (split.source.2.2.1.data.incidence.portEdge ports.second)))) = _
  rw [retainedBoundary_fullSegment_edgeReader split.trace
    (split.source.2.2.1.data.incidence.maximalOvSegmentOf
      (split.source.2.2.1.data.incidence.portEdge ports.first))
    (split.source.2.2.1.data.incidence.mem_maximalOvSegmentOf
      (split.source.2.2.1.data.incidence.portEdge ports.first)),
    retainedBoundary_fullSegment_edgeReader split.trace
    (split.source.2.2.1.data.incidence.maximalOvSegmentOf
      (split.source.2.2.1.data.incidence.portEdge ports.second))
    (split.source.2.2.1.data.incidence.mem_maximalOvSegmentOf
      (split.source.2.2.1.data.incidence.portEdge ports.second))]
  simpa only [definition510OAtomBottomEdgePair, Sym2.map_mk, ports] using
    split.trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom

/-- The actual retained O-atom's complete unordered source-edge pair is the
literal original selected overlap. No supplied retained boundary or edge
alignment premise is used, and no ordering of its bottom ports is assumed. -/
theorem retainedSelectedOAtom_source_pair
    (atom : (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular).molecule.data.incidence.OAtom) :
    Sym2.map
        (fun endpoint : Definition57ExactClusterEdge
            (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
              split regular) =>
          split.retainedSourceDeletedEdgeEmbedding endpoint.2.1)
        (definition57ExactOAtomClusterEdgePair
          (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular)
          ((definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
            split regular).layerOAtom atom)) =
      Sym2.mk
        (split.realization.retainedOAtomEquivSelectionForestEdge atom).1.firstEdge
        (split.realization.retainedOAtomEquivSelectionForestEdge atom).1.secondEdge := by
  let full := retainedBoundary_fullTargetOneLayer split regular
  let raw := retainedBoundary_rawRetainedOneLayer split regular
  let fullReader : Definition57ExactClusterEdge full →
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.Edge :=
    fun endpoint =>
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule.cSkeletonEdgeEquivEdge
        (split.trace.allODeletion.cSkeletonEdgeEquiv endpoint.2.1)
  let originalAtom : full.molecule.data.incidence.OAtom :=
    (split.realization.retainedRestriction.oAtomEquivSelectedSource atom).1
  have wholePair := definition57ExactOAtomClusterEdgePair_selectedSource
    (source := full) (target := raw) split.realization.retainedRestriction
    (raw.layerOAtom atom)
  change Sym2.map
      (fun endpoint : Definition57ExactClusterEdge raw =>
        split.retainedSourceDeletedEdgeEmbedding endpoint.2.1)
      (definition57ExactOAtomClusterEdgePair raw (raw.layerOAtom atom)) = _
  calc
    _ = Sym2.map fullReader
        (Sym2.map
          (definition57ExactClusterEdgeEmbeddingSelectedSource
            (source := full) (target := raw) split.realization.retainedRestriction)
          (definition57ExactOAtomClusterEdgePair raw (raw.layerOAtom atom))) := by
      rw [Sym2.map_map]
      rfl
    _ = Sym2.map fullReader
        (definition57ExactOAtomClusterEdgePair full
          (definition57ExactLayerOAtomSelectedSource
            (source := full) (target := raw) split.realization.retainedRestriction
            (raw.layerOAtom atom))) :=
      congrArg (Sym2.map fullReader) wholePair
    _ = Sym2.mk
        (split.trace.canonicalTargetOAtomEquivSet originalAtom).1.firstEdge
        (split.trace.canonicalTargetOAtomEquivSet originalAtom).1.secondEdge := by
      exact retainedBoundary_fullOAtom_source_pair split regular originalAtom
    _ = _ := rfl

/-- Construct the existing retained equation-(5.29) boundary from the actual
split geometry. The arbitrary equation-(5.10) boundary, dynamics, associated
transport and event-conditional interaction contexts are kept as supplied. -/
def retainedEquation529Boundary
    {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1)
    (equation510Boundary : Definition57ExactEquation510CarrierBoundary N ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular))
    (rule : Definition51ModifiedEvolutionRule d N epsilon)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (associated : Definition57AssociatedTransportRealization d ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular) epsilon tau)
    (interactionContext : ∀ (z : Definition51FullConfiguration d N)
      (index : Definition510AllowedPrimeIndex
        (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
        parameters.Lambda split.two_le_Lambda split.source.2.1),
      Definition53TruncatedMoleculeEvent truncated
          (equation510Boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              equation510Boundary.clusters index).first.1) z →
      Definition53TruncatedMoleculeEvent truncated
          (equation510Boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              equation510Boundary.clusters index).second.1) z →
        Definition57FixedInteractionContext truncated
          (equation510Boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              equation510Boundary.clusters index).first.1)
          (equation510Boundary.clusters.molecule
            (split.retainedAllowedPrimePair regular small
              equation510Boundary.clusters index).second.1) z) :
    Definition510Equation529RetainedBoundary (d := d)
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda parameters.Gamma
      split.source.2.1 epsilon tau where
  regular := small
  retained :=
    definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule split regular
  retained_isF := regular.1
  selectedOAtomEquiv := split.realization.retainedOAtomEquivSelectionForestEdge
  lineEmbedding := {
    toFun := fun line => split.trace.chain.lineToStartEquiv
      (split.realization.retainedRestriction.lineEquiv.symm line).1
    inj' := by
      intro first second equal
      apply split.realization.retainedRestriction.lineEquiv.symm.injective
      exact Subtype.ext (split.trace.chain.lineToStartEquiv.injective equal)
  }
  lineLabel_eq := by
    intro line
    change split.realization.retained.labels line =
      definition510BaseLineLabeling
        (definition510Equation525PhysicalUnderlyingBase split.source.1)
        (split.trace.chain.lineToStartEquiv
          (split.realization.retainedRestriction.lineEquiv.symm line).1)
    calc
      split.realization.retained.labels line =
          split.source.2.2.1.labels
            (split.realization.retainedRestriction.lineEquiv.symm line).1 := by
        have label := split.realization.retainedLabel_map
          (split.realization.retainedRestriction.lineEquiv.symm line)
        simpa only [Equiv.apply_symm_apply] using label
      _ = _ := split.trace.chain.label_lineToStartEquiv
        (split.realization.retainedRestriction.lineEquiv.symm line).1
  sourceDeletedEdge := split.retainedSourceDeletedEdgeEmbedding
  selectedOAtom_source_pair := split.retainedSelectedOAtom_source_pair regular
  sourceDeletedEdge_on_line := split.retainedSourceDeletedEdgeEmbedding_on_line
  rule := rule
  truncated := truncated
  equation510Boundary := equation510Boundary
  associated := associated
  allowedPrimePair := split.retainedAllowedPrimePair regular small equation510Boundary.clusters
  allowedPrimePair_first_source :=
    split.retainedAllowedPrimePair_first_source regular small equation510Boundary.clusters
  allowedPrimePair_second_source :=
    split.retainedAllowedPrimePair_second_source regular small equation510Boundary.clusters
  interactionContext := interactionContext


end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
