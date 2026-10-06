module

public import Boltzmann.HardSphere.PhysicalRetainedOwnerRegion

/-!
# Exact base-cluster ancestry of the supplied retained deleted-edge map

The existing physical split link supplies actual creation/restriction
geometry and equality of the retained molecule. Its original supplied
sourceDeletedEdge is preserved literally. Its on-line law, together with
the proved physical line ancestry, determines its exact BASE C-component,
not merely its selected-forest component or Definition-5.14 owner.

The result is the actual inverse-trace reader of the retained deleted
cluster. This also certifies exact retained-region membership for every
cluster-owned segment, including atom-free lines. No serial raw-edge
identity with the creation trace, new link, local boundary or dynamical
compatibility is assumed or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem retainedBaseCluster_line_of_eq
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (M : Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s))
    (equal : M = split.retainedOwnerMolecule small)
    (line : M.1.data.incidence.Line) :
    split.trace.baseClusterEquivTargetDeletedCluster.symm
        (split.realization.retainedClusterEquivTargetRetainedCluster
          (cast (congrArg (fun A => Definition57ExactCluster A.1) equal)
            (definition57ExactClusterOfLine M.1 line))).1 =
      (definition510Equation525PhysicalUnderlyingBase split.source.1).1.data.incidence.moleculeComponentOfLine
          (definition510Equation525PhysicalUnderlyingBase split.source.1).1.wellFormed.lineEndWellFormed
          (split.trace.chain.lineToStartEquiv
            (split.realization.retainedRestriction.lineEquiv.symm
              (cast (congrArg (fun A => A.1.data.incidence.Line) equal) line)).1) := by
  subst M
  have clusterMap :
      (split.realization.retainedClusterEquivTargetRetainedCluster
        (definition57ExactClusterOfLine (split.retainedOwnerMolecule small).1 line)).1 =
      definition57ExactClusterOfLine split.source.2.2.1
        (split.realization.retainedRestriction.lineEquiv.symm line).1 := by
    have mapped := congrArg Subtype.val
      (split.realization.retainedRestriction.deletedClusterEquivSelectedSource_lineEquiv
        (split.realization.retainedRestriction.lineEquiv.symm line))
    rw [Equiv.apply_symm_apply] at mapped
    exact mapped
  exact (congrArg split.trace.baseClusterEquivTargetDeletedCluster.symm clusterMap).trans
    (split.trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine
      (split.realization.retainedRestriction.lineEquiv.symm line).1)

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots}
  (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
    (d := d) split regular epsilon tau)

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)

/-- The literal retained-cluster reader of a line is its actual original
base component before all creations. -/
theorem retainedClusterBaseReader_clusterOfLine
    (line : link.realization.retained.molecule.data.incidence.Line) :
    link.retainedClusterBaseReader
        (definition57ExactClusterOfLine link.realization.retained.molecule line) =
      (Base).1.data.incidence.moleculeComponentOfLine (Base).1.wellFormed.lineEndWellFormed
        (split.trace.chain.lineToStartEquiv
          (split.realization.retainedRestriction.lineEquiv.symm
            (cast (congrArg (fun M => M.1.data.incidence.Line)
              link.retainedOwnerMolecule_eq) line)).1) := by
  exact retainedBaseCluster_line_of_eq split link.realization.regular
    link.realization.retainedExactFAtRoot link.retainedOwnerMolecule_eq line

/-- The supplied source-deleted edge has exactly the actual inverse-trace
BASE cluster of its complete retained cluster-owned endpoint. -/
theorem sourceDeletedEdge_baseCluster_eq_retainedClusterBaseReader
    (endpoint : Definition57ExactClusterEdge link.realization.retained) :
    (Base).1.data.incidence.moleculeComponentOfEdge
        (link.realization.sourceDeletedEdge endpoint.2.1) =
      link.retainedClusterBaseReader endpoint.1 := by
  obtain ⟨representative, member, clusterEq⟩ := endpoint.2.2
  let line := link.realization.retained.molecule.data.incidence.lineOfEdge representative
  have sourceLine : (Base).1.data.incidence.lineOfEdge
      (link.realization.sourceDeletedEdge endpoint.2.1) =
      link.realization.lineEmbedding line :=
    link.realization.sourceDeletedEdge_on_line endpoint.2.1 line
      ⟨representative, member, rfl⟩
  have owner : definition57ExactClusterOfLine link.realization.retained.molecule line =
      endpoint.1 :=
    (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
      link.realization.retained.molecule line representative rfl).symm.trans clusterEq
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine, sourceLine,
    link.lineEmbedding_eq_actualTrace line]
  exact (link.retainedClusterBaseReader_clusterOfLine line).symm.trans
    (congrArg link.retainedClusterBaseReader owner)

/-- A supplied source edge lies in the exact original retained-slot region
iff its retained cluster owner belongs to that actual slot. -/
theorem sourceDeletedEdge_baseCluster_mem_retainedOwnerBaseRegion_iff
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))
    (endpoint : Definition57ExactClusterEdge link.realization.retained) :
    (Base).1.data.incidence.moleculeComponentOfEdge
        (link.realization.sourceDeletedEdge endpoint.2.1) ∈
        link.retainedOwnerBaseRegion Hprev part ↔
      definition57ExactComponentOfCluster link.realization.retained.molecule endpoint.1 ∈
        definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part := by
  rw [link.sourceDeletedEdge_baseCluster_eq_retainedClusterBaseReader endpoint]
  exact link.retainedClusterBaseReader_mem_region_iff Hprev part endpoint.1

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
