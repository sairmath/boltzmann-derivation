module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalClusterDocking
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525DeletionNormalForm
public import Boltzmann.Molecule.EdgeOrder

/-!
# Canonical reconstruction deleted-edge naturality

A line-coherent all-O normal-form witness already fixes its terminal raw-edge
action.  Indeed, the canonical C-skeleton transport across the source
isomorphism preserves the bottom-to-top order on each terminal particle
line, while the stored line law identifies the target line.  Certified
line-path positions then force this canonical edge transport to agree with
the edge action of the witness's terminal isomorphism.

The canonical cluster reconstruction factors its deleted-edge equivalence
through the complete deletion's C-skeleton equivalence and the component
restriction naming.  Combining that exact factorization with terminal-edge
uniqueness proves naturality of reconstructed deleted edges.  No edge
coherence field or additional mathematical premise is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ}

/-- The canonical terminal edge transport across isomorphic sources sends
each first terminal edge to the line prescribed by the normal-form witness's
stored line law. -/
theorem AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    (edge : firstTarget.incidence.Edge) :
    secondTarget.incidence.lineOfEdge
        (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
          edge) =
      normalForm.targetIso.incidenceIso.lineEquiv
        (firstTarget.incidence.lineOfEdge edge) := by
  let firstSegment :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge
  let sourceSegment := first.cSkeletonEdgeEquiv.symm firstSegment
  let sourceEdge := Classical.choose sourceSegment.nonempty
  let secondSourceEdge := sourceIso.incidenceIso.edgeEquiv sourceEdge
  let secondTargetEdge :=
    definition57AllODeletionEdgeMap second secondSourceEdge
  have hfirstSegment : first.cSkeletonEdgeEquiv sourceSegment = firstSegment :=
    first.cSkeletonEdgeEquiv.apply_symm_apply firstSegment
  have hfirstMem :
      definition57AllODeletionEdgeMap first sourceEdge ∈ firstSegment.1 := by
    rw [← hfirstSegment]
    exact definition57AllODeletion_mem_cSkeletonEdgeEquiv first sourceSegment
      (Classical.choose_spec sourceSegment.nonempty)
  have hedgeMem : edge ∈ firstSegment.1 := by
    rw [show firstSegment = firstTarget.incidence.maximalOvSegmentOf edge from
      first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply edge]
    exact firstTarget.incidence.mem_maximalOvSegmentOf edge
  have hfirstEdge :
      definition57AllODeletionEdgeMap first sourceEdge = edge := by
    apply (first.target_isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
    exact firstTarget.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      firstSegment hfirstMem hedgeMem
  have hsecondMem : secondTargetEdge ∈
      (second.cSkeletonEdgeEquiv
        (sourceIso.incidenceIso.cSkeletonEdgeEquiv sourceSegment)).1 := by
    exact definition57AllODeletion_mem_cSkeletonEdgeEquiv second
      (sourceIso.incidenceIso.cSkeletonEdgeEquiv sourceSegment)
      ((sourceIso.incidenceIso.mem_cSkeletonEdgeEquiv_iff
        sourceSegment sourceEdge).mpr
        (Classical.choose_spec sourceSegment.nonempty))
  have hsecondEdge :
      AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second edge =
        secondTargetEdge := by
    apply (second.target_isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
    exact secondTarget.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      (second.cSkeletonEdgeEquiv
        (sourceIso.incidenceIso.cSkeletonEdgeEquiv sourceSegment))
      (by
        change second.target_isCMolecule.cSkeletonEdgeRepresentative
            (second.cSkeletonEdgeEquiv
              (sourceIso.incidenceIso.cSkeletonEdgeEquiv
                (first.cSkeletonEdgeEquiv.symm
                  (first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm
                    edge)))) ∈ _
        exact second.target_isCMolecule.cSkeletonEdgeRepresentative_mem _)
      hsecondMem
  rw [hsecondEdge]
  calc
    secondTarget.incidence.lineOfEdge secondTargetEdge =
        second.lineEquiv
          (secondSource.incidence.lineOfEdge secondSourceEdge) :=
      definition57AllODeletion_lineOfEdge_map second secondSourceEdge
    _ = second.lineEquiv
          (sourceIso.incidenceIso.lineEquiv
            (firstSource.incidence.lineOfEdge sourceEdge)) := by
      rw [sourceIso.incidenceIso.lineOfEdge_map]
    _ = normalForm.targetIso.incidenceIso.lineEquiv
          (first.lineEquiv
            (firstSource.incidence.lineOfEdge sourceEdge)) :=
      (normalForm.lineEquiv_map
        (firstSource.incidence.lineOfEdge sourceEdge)).symm
    _ = normalForm.targetIso.incidenceIso.lineEquiv
          (firstTarget.incidence.lineOfEdge edge) := by
      rw [← definition57AllODeletion_lineOfEdge_map first sourceEdge,
        hfirstEdge]

private theorem canonicalEdgePrecedes_map
    {first second : RawIncidence}
    (iso : RawIncidenceIso first second)
    {lower upper : first.Edge}
    (h : first.EdgePrecedes lower upper) :
    second.EdgePrecedes (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  induction h with
  | single hnext =>
      apply Relation.TransGen.single
      rcases hnext with ⟨atom, hserial⟩
      exact ⟨iso.atomEquiv atom, iso.serialAt hserial⟩
  | tail _ hnext ih =>
      apply Relation.TransGen.tail ih
      rcases hnext with ⟨atom, hserial⟩
      exact ⟨iso.atomEquiv atom, iso.serialAt hserial⟩

private theorem canonicalEdgePrecedes_map_iff
    {first second : RawIncidence}
    (iso : RawIncidenceIso first second)
    (lower upper : first.Edge) :
    second.EdgePrecedes (iso.edgeEquiv lower) (iso.edgeEquiv upper) ↔
      first.EdgePrecedes lower upper := by
  constructor
  · intro h
    have hback := canonicalEdgePrecedes_map iso.symm h
    simpa [RawIncidenceIso.symm] using hback
  · exact canonicalEdgePrecedes_map iso

private theorem canonicalEdgePosition_map
    {first second : RawIncidence}
    (iso : RawIncidenceIso first second)
    (hfirst : first.LinePathWellFormed)
    (hsecond : second.LinePathWellFormed)
    (edge : first.Edge) :
    hsecond.edgePosition (iso.edgeEquiv edge) = hfirst.edgePosition edge := by
  classical
  unfold RawIncidence.LinePathWellFormed.edgePosition
  have hfinset : hsecond.edgePredecessors (iso.edgeEquiv edge) =
      Finset.image iso.edgeEquiv (hfirst.edgePredecessors edge) := by
    ext current
    constructor
    · intro hcurrent
      have hprecedes : second.EdgePrecedes current
          (iso.edgeEquiv edge) := by
        simpa using hcurrent
      let sourceCurrent := iso.edgeEquiv.symm current
      have hsource : first.EdgePrecedes sourceCurrent edge := by
        apply (canonicalEdgePrecedes_map_iff iso sourceCurrent edge).mp
        simpa [sourceCurrent] using hprecedes
      exact Finset.mem_image.mpr
        ⟨sourceCurrent, by simpa using hsource,
          iso.edgeEquiv.apply_symm_apply current⟩
    · intro hcurrent
      rcases Finset.mem_image.mp hcurrent with ⟨sourceCurrent, hsource, rfl⟩
      have hprecedes : first.EdgePrecedes sourceCurrent edge := by
        simpa using hsource
      simpa using canonicalEdgePrecedes_map iso hprecedes
  rw [hfinset, Finset.card_image_of_injective _ iso.edgeEquiv.injective]

private theorem canonicalTerminalEdgeEquivOfSourceIso_serialAt
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    {atom : firstTarget.incidence.Atom}
    {lower upper : firstTarget.incidence.Edge}
    (hserial : firstTarget.incidence.SerialAt atom lower upper) :
    secondTarget.incidence.SerialAt
      (AllODeletion.terminalAtomEquivOfSourceIso sourceIso first second atom)
      (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second lower)
      (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second upper) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (AllODeletion.terminalEdgeAtAtomOnSide_ofSourceIso_iff
      sourceIso first second lower atom .bottom).mpr hserial.1
  · exact (AllODeletion.terminalEdgeAtAtomOnSide_ofSourceIso_iff
      sourceIso first second upper atom .top).mpr hserial.2.1
  · rw [AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
        sourceIso first second normalForm lower,
      AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
        sourceIso first second normalForm upper,
      hserial.2.2]

private theorem canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    {lower upper : firstTarget.incidence.Edge}
    (h : firstTarget.incidence.EdgePrecedes lower upper) :
    secondTarget.incidence.EdgePrecedes
      (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second lower)
      (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second upper) := by
  induction h with
  | single hnext =>
      apply Relation.TransGen.single
      rcases hnext with ⟨atom, hserial⟩
      exact ⟨AllODeletion.terminalAtomEquivOfSourceIso
        sourceIso first second atom,
        canonicalTerminalEdgeEquivOfSourceIso_serialAt
          sourceIso first second normalForm hserial⟩
  | tail _ hnext ih =>
      apply Relation.TransGen.tail ih
      rcases hnext with ⟨atom, hserial⟩
      exact ⟨AllODeletion.terminalAtomEquivOfSourceIso
        sourceIso first second atom,
        canonicalTerminalEdgeEquivOfSourceIso_serialAt
          sourceIso first second normalForm hserial⟩

private theorem canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes_iff
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    (lower upper : firstTarget.incidence.Edge) :
    secondTarget.incidence.EdgePrecedes
        (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second lower)
        (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second upper) ↔
      firstTarget.incidence.EdgePrecedes lower upper := by
  constructor
  · intro htarget
    have hsame : firstTarget.incidence.lineOfEdge lower =
        firstTarget.incidence.lineOfEdge upper := by
      apply normalForm.targetIso.incidenceIso.lineEquiv.injective
      rw [← AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
          sourceIso first second normalForm lower,
        ← AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
          sourceIso first second normalForm upper]
      exact secondTarget.incidence.lineOfEdge_eq_of_edgePrecedes htarget
    have hne : lower ≠ upper := by
      intro heq
      subst upper
      exact second.target_wellFormed.linePathWellFormed.edgePrecedes_irrefl _
        htarget
    rcases first.target_wellFormed.linePathWellFormed
        |>.edgePrecedes_total_of_same_line hsame hne with
      hforward | hreverse
    · exact hforward
    · have hmapped := canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes
        sourceIso first second normalForm hreverse
      exact False.elim
        (second.target_wellFormed.linePathWellFormed.edgePrecedes_asymm
          htarget hmapped)
  · exact canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes
      sourceIso first second normalForm

private theorem canonicalTerminalEdgeEquivOfSourceIso_edgePosition
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    (edge : firstTarget.incidence.Edge) :
    second.target_wellFormed.linePathWellFormed.edgePosition
        (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
          edge) =
      first.target_wellFormed.linePathWellFormed.edgePosition edge := by
  classical
  unfold RawIncidence.LinePathWellFormed.edgePosition
  have hfinset :
      second.target_wellFormed.linePathWellFormed.edgePredecessors
          (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
            edge) =
        Finset.image
          (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second)
          (first.target_wellFormed.linePathWellFormed.edgePredecessors
            edge) := by
    ext current
    constructor
    · intro hcurrent
      have hprecedes : secondTarget.incidence.EdgePrecedes current
          (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
            edge) := by
        simpa using hcurrent
      let sourceCurrent :=
        (AllODeletion.terminalEdgeEquivOfSourceIso
          sourceIso first second).symm current
      have hsource : firstTarget.incidence.EdgePrecedes sourceCurrent edge := by
        apply (canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes_iff
          sourceIso first second normalForm sourceCurrent edge).mp
        simpa [sourceCurrent] using hprecedes
      exact Finset.mem_image.mpr
        ⟨sourceCurrent, by simpa using hsource,
          (AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
            ).apply_symm_apply current⟩
    · intro hcurrent
      rcases Finset.mem_image.mp hcurrent with
        ⟨sourceCurrent, hsource, rfl⟩
      have hprecedes : firstTarget.incidence.EdgePrecedes sourceCurrent edge := by
        simpa using hsource
      simpa using canonicalTerminalEdgeEquivOfSourceIso_edgePrecedes
        sourceIso first second normalForm hprecedes
  rw [hfinset, Finset.card_image_of_injective _
    (AllODeletion.terminalEdgeEquivOfSourceIso
      sourceIso first second).injective]

/-- The line law of an all-O normal-form witness uniquely determines its
terminal raw-edge action: it is the canonical C-skeleton transport across the
source isomorphism and the two deletion chains. -/
theorem AllODeletionIsoNormalFormWitness.targetIso_edgeEquiv_eq_terminalEdgeEquivOfSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    (edge : firstTarget.incidence.Edge) :
    normalForm.targetIso.incidenceIso.edgeEquiv edge =
      AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second edge := by
  apply second.target_wellFormed.linePathWellFormed
    |>.edgePosition_injective_of_same_line
  · rw [normalForm.targetIso.incidenceIso.lineOfEdge_map]
    exact (AllODeletionIsoNormalFormWitness.terminalEdgeEquivOfSourceIso_lineOfEdge
      sourceIso first second normalForm edge).symm
  · rw [canonicalEdgePosition_map normalForm.targetIso.incidenceIso
      first.target_wellFormed.linePathWellFormed
      second.target_wellFormed.linePathWellFormed edge,
      canonicalTerminalEdgeEquivOfSourceIso_edgePosition
        sourceIso first second normalForm edge]

/-- Source-to-terminal deleted-edge transport is natural with respect to
the source isomorphism and the two complete deletion chains. -/
theorem definition57ExactClusterSourceDeletedEdgeTargetEquiv_natural
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (cluster : Definition57ExactCluster source.molecule)
    (edge : Definition57ExactClusterDeletedEdge source cluster) :
    definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        (definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster edge) =
      AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        (globalDeletion source).deletion (globalDeletion target).deletion
        (definition57ExactClusterSourceDeletedEdgeTargetEquiv source
          (globalDeletion source) cluster edge) := by
  unfold definition57ExactClusterSourceDeletedEdgeTargetEquiv
    definition57ExactClusterDeletedEdgeEquiv
    AllODeletion.terminalEdgeEquivOfSourceIso
    AllODeletion.terminalCSkeletonEdgeEquivOfSourceIso
    definition57ExactClusterTargetEdgeSegmentEquiv
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

/-- Read the ambient target edge represented by the image of a canonically
named restricted edge under a component-restriction data isomorphism whose
target component set has been rewritten along an equality. -/
theorem componentRestrictionDataIsoCastTarget_edgeNaming
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (hcomponents :
      sourceComponents.map iso.exactComponentEquiv.toEmbedding =
        targetComponents)
    (edge : (componentRestrictionData source.data source.wellFormed
      sourceComponents).incidence.Edge) :
    ((componentRestrictionEdgeNaming target.data targetComponents).symm
      ((moleculeDataIsoCastTarget
        (congrArg
          (componentRestrictionData target.data target.wellFormed)
          hcomponents)
        (iso.componentRestrictionDataIso sourceComponents)
        ).incidenceIso.edgeEquiv edge)).1 =
      iso.dataIso.incidenceIso.edgeEquiv
        (((componentRestrictionEdgeNaming source.data sourceComponents).symm
          edge).1) := by
  subst targetComponents
  let retained :=
    (componentRestrictionEdgeNaming source.data sourceComponents).symm edge
  have hedge :
      componentRestrictionEdgeNaming source.data sourceComponents retained =
        edge :=
    (componentRestrictionEdgeNaming source.data sourceComponents
      ).apply_symm_apply edge
  change ((componentRestrictionEdgeNaming target.data
      (sourceComponents.map iso.exactComponentEquiv.toEmbedding)).symm
    ((iso.componentRestrictionDataIso sourceComponents).incidenceIso.edgeEquiv
      edge)).1 = _
  rw [← hedge]
  change ((componentRestrictionEdgeNaming target.data
      (sourceComponents.map iso.exactComponentEquiv.toEmbedding)).symm
    (iso.componentRestrictionEdgeEquiv sourceComponents
      (componentRestrictionEdgeNaming source.data sourceComponents
        retained))).1 = _
  rw [iso.componentRestrictionEdgeEquiv_naming]
  rw [Equiv.symm_apply_apply]
  simp [retained]

set_option maxHeartbeats 1000000 in
/-- The reconstructed carrier isomorphism reads on canonical target-edge
names as the terminal data isomorphism supplied by the normal-form witness. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDataIso_targetEdge
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (edge : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.Edge) :
    (definition57ExactClusterTargetEdgeEquiv target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        edge)).1 =
      witness.normalForm.targetIso.incidenceIso.edgeEquiv
        ((definition57ExactClusterTargetEdgeEquiv source
          (globalDeletion source) cluster edge).1) := by
  change
    ((componentRestrictionEdgeNaming (globalDeletion target).target
      {definition57ExactClusterTargetComponent target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)}).symm
      ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        edge)).1 =
      witness.normalForm.targetIso.incidenceIso.edgeEquiv
        (((componentRestrictionEdgeNaming (globalDeletion source).target
          {definition57ExactClusterTargetComponent source
            (globalDeletion source) cluster}).symm edge).1)
  let terminalIso := MoleculeDataIso.toPulledPhysicalIso
    (definition57ExactGlobalDeletionLabeledTarget source
      (globalDeletion source))
    (globalDeletion target).wellFormed
    (moleculeDataIsoCastSource
      (definition57ExactGlobalDeletionLabeledTarget_data source
        (globalDeletion source)).symm
      witness.normalForm.targetIso)
  have hcomponents :
      ({definition57ExactClusterTargetComponent source
          (globalDeletion source) cluster} :
        Finset (globalDeletion source).target.incidence.MoleculeComponent).map
          terminalIso.exactComponentEquiv.toEmbedding =
        {definition57ExactClusterTargetComponent target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)} :=
    (Finset.map_singleton terminalIso.exactComponentEquiv.toEmbedding
      (definition57ExactClusterTargetComponent source
        (globalDeletion source) cluster)).trans
      (congrArg Singleton.singleton
        (witness.component_coherence cluster).symm)
  have hread := componentRestrictionDataIsoCastTarget_edgeNaming
    terminalIso
    {definition57ExactClusterTargetComponent source
      (globalDeletion source) cluster}
    {definition57ExactClusterTargetComponent target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)}
    hcomponents edge
  simp [terminalIso, moleculeDataIsoCastSource,
    definition57ExactGlobalDeletionLabeledTarget_data,
    MoleculeDataIso.pulledLabeledMolecule,
    MoleculeDataIso.toPulledPhysicalIso] at hread
  convert hread using 1
  unfold Definition57ExactCanonicalDockingWitness.reconstructionDataIso
  all_goals rfl

set_option maxHeartbeats 1000000 in
/-- Reconstructed deleted edges commute with the canonical reconstruction
isomorphism and the original molecule relabeling.  This is the exact edge
square needed by canonical joined-pair docking. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDeletedEdge_map
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (edge : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.CSkeletonEdge) :
    definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((witness.reconstructionDataIso cluster).incidenceIso
            |>.cSkeletonEdgeEquiv edge) =
      definition57ExactClusterDeletedEdgeEquiv
        relabeling.dataIso.incidenceIso cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv source
          (globalDeletion source) cluster edge) := by
  let sourceReconstruction :=
    definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster
  let targetCluster :=
    definition57ExactEquation510UniformClusterEquiv relabeling cluster
  let targetReconstruction :=
    definition57ExactClusterReconstructionData target
      (globalDeletion target) targetCluster
  let reconstructionIso := witness.reconstructionDataIso cluster
  let sourceEdge :=
    (definition57ExactClusterReconstructionData_isCMolecule source
      (globalDeletion source) cluster).cSkeletonEdgeRepresentative edge
  have hsourceSegment :
      sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge = edge := by
    exact (definition57ExactClusterReconstructionData_isCMolecule source
      (globalDeletion source) cluster).cSkeletonEdgeEquivEdge.symm_apply_apply
        edge
  have htargetSegment :
      targetReconstruction.incidence.maximalOvSegmentOf
          (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
        reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge := by
    calc
      targetReconstruction.incidence.maximalOvSegmentOf
            (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
          reconstructionIso.incidenceIso.cSkeletonEdgeEquiv
            (sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge) :=
        (reconstructionIso.incidenceIso
          |>.cSkeletonEdgeEquiv_maximalOvSegmentOf sourceEdge).symm
      _ = reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge := by
        rw [hsourceSegment]
  have hsourceFactor :=
    definition57ExactCluster_targetEdgeEquiv_source source
      (globalDeletion source) cluster sourceEdge
  rw [show sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge =
      edge from hsourceSegment] at hsourceFactor
  have htargetFactor :=
    definition57ExactCluster_targetEdgeEquiv_source target
      (globalDeletion target) targetCluster
      (reconstructionIso.incidenceIso.edgeEquiv sourceEdge)
  rw [show targetReconstruction.incidence.maximalOvSegmentOf
      (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
        reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge from
      htargetSegment] at htargetFactor
  apply (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
    (globalDeletion target) targetCluster).injective
  apply Subtype.ext
  calc
    (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        (globalDeletion target) targetCluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target) targetCluster
          (reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge))).1 =
      (definition57ExactClusterTargetEdgeEquiv target
        (globalDeletion target) targetCluster
        (reconstructionIso.incidenceIso.edgeEquiv sourceEdge)).1 :=
      congrArg Subtype.val htargetFactor.symm
    _ = witness.normalForm.targetIso.incidenceIso.edgeEquiv
        ((definition57ExactClusterTargetEdgeEquiv source
          (globalDeletion source) cluster sourceEdge).1) :=
      Definition57ExactCanonicalDockingWitness.reconstructionDataIso_targetEdge witness cluster sourceEdge
    _ = AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        (globalDeletion source).deletion (globalDeletion target).deletion
        ((definition57ExactClusterTargetEdgeEquiv source
          (globalDeletion source) cluster sourceEdge).1) :=
      AllODeletionIsoNormalFormWitness.targetIso_edgeEquiv_eq_terminalEdgeEquivOfSourceIso relabeling.dataIso
        (globalDeletion source).deletion (globalDeletion target).deletion
        witness.normalForm _
    _ = AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        (globalDeletion source).deletion (globalDeletion target).deletion
        ((definition57ExactClusterSourceDeletedEdgeTargetEquiv source
          (globalDeletion source) cluster
          (definition57ExactClusterReconstructionDeletedEdgeEquiv source
            (globalDeletion source) cluster edge)).1) := by
      rw [hsourceFactor]
    _ = (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        (globalDeletion target) targetCluster
        (definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster
          (definition57ExactClusterReconstructionDeletedEdgeEquiv source
            (globalDeletion source) cluster edge))).1 :=
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv_natural cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv source
          (globalDeletion source) cluster edge)).symm

end

end Boltzmann.HardSphere
