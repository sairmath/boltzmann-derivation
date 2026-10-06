module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitness
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterDocking

/-!
# Canonical cluster docking

The canonical equation-(5.10) reconstruction at corresponding exact
clusters is transported through the line-coherent all-O normal-form
witness.  The derived component-coherence theorem identifies the selected
singleton components, while the normal-form line law identifies the
physical source line carried by every canonically named restricted line.
Consequently the reconstruction-data isomorphism intertwines the
reconstructed particle labels through the induced ambient permutation and
carries the source particle set onto the target particle set.

This discharges the complete cluster-molecule docking family for the
canonical carrier family.  The per-relabeling canonical docking witness
remains an explicit premise; in particular, no unconditional all-O
confluence inhabitant is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- Read the ambient target line represented by the image of a canonically
named restricted line under a component-restriction data isomorphism whose
target component set has been rewritten along an equality. -/
theorem componentRestrictionDataIsoCastTarget_lineNaming
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceComponents : Finset source.data.incidence.MoleculeComponent)
    (targetComponents : Finset target.data.incidence.MoleculeComponent)
    (hcomponents :
      sourceComponents.map iso.exactComponentEquiv.toEmbedding =
        targetComponents)
    (line : (componentRestrictionData source.data source.wellFormed
      sourceComponents).incidence.Line) :
    ((componentRestrictionLineNaming target.data target.wellFormed
        targetComponents).symm
      ((moleculeDataIsoCastTarget
        (congrArg
          (componentRestrictionData target.data target.wellFormed)
          hcomponents)
        (iso.componentRestrictionDataIso sourceComponents)
        ).incidenceIso.lineEquiv line)).1 =
      iso.dataIso.incidenceIso.lineEquiv
        (((componentRestrictionLineNaming source.data source.wellFormed
          sourceComponents).symm line).1) := by
  subst targetComponents
  let retained :=
    (componentRestrictionLineNaming source.data source.wellFormed
      sourceComponents).symm line
  have hline :
      componentRestrictionLineNaming source.data source.wellFormed
          sourceComponents retained = line :=
    (componentRestrictionLineNaming source.data source.wellFormed
      sourceComponents).apply_symm_apply line
  change ((componentRestrictionLineNaming target.data target.wellFormed
      (sourceComponents.map iso.exactComponentEquiv.toEmbedding)).symm
    ((iso.componentRestrictionDataIso sourceComponents).incidenceIso.lineEquiv
      line)).1 = _
  rw [← hline]
  change ((componentRestrictionLineNaming target.data target.wellFormed
      (sourceComponents.map iso.exactComponentEquiv.toEmbedding)).symm
    (iso.componentRestrictionLineEquiv sourceComponents
      (componentRestrictionLineNaming source.data source.wellFormed
        sourceComponents retained))).1 = _
  rw [iso.componentRestrictionLineEquiv_naming]
  rw [Equiv.symm_apply_apply]
  simp [retained]

set_option maxHeartbeats 1000000 in
/-- The reconstructed carrier isomorphism reads on canonical line names as
the terminal data isomorphism supplied by the normal-form witness. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDataIso_targetLine
    {ell : ℕ}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.Line) :
    ((componentRestrictionLineNaming (globalDeletion target).target
        (globalDeletion target).wellFormed
        {definition57ExactClusterTargetComponent target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)}).symm
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line)).1 =
      witness.normalForm.targetIso.incidenceIso.lineEquiv
        (((componentRestrictionLineNaming (globalDeletion source).target
          (globalDeletion source).wellFormed
          {definition57ExactClusterTargetComponent source
            (globalDeletion source) cluster}).symm line).1) := by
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
  have hread := componentRestrictionDataIsoCastTarget_lineNaming
    terminalIso
    {definition57ExactClusterTargetComponent source
      (globalDeletion source) cluster}
    {definition57ExactClusterTargetComponent target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)}
    hcomponents line
  simp [terminalIso, moleculeDataIsoCastSource,
    definition57ExactGlobalDeletionLabeledTarget_data,
    MoleculeDataIso.pulledLabeledMolecule,
    MoleculeDataIso.toPulledPhysicalIso] at hread
  convert hread using 1
  · unfold Definition57ExactCanonicalDockingWitness.reconstructionDataIso
    rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- The physical source line selected by the reconstructed carrier
isomorphism is the relabeling of the source reconstruction's selected
physical line. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDataIso_sourceLine
    {ell : ℕ}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.Line) :
    definition57ExactClusterSourceLine target (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
          line) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (definition57ExactClusterSourceLine source (globalDeletion source)
          cluster line) := by
  unfold definition57ExactClusterSourceLine
  rw [witness.reconstructionDataIso_targetLine cluster line]
  let sourceLine := (globalDeletion source).deletion.lineEquiv.symm
    (((componentRestrictionLineNaming (globalDeletion source).target
      (globalDeletion source).wellFormed
      {definition57ExactClusterTargetComponent source
        (globalDeletion source) cluster}).symm line).1)
  have hmap := witness.normalForm.lineEquiv_map sourceLine
  have hsource : (globalDeletion source).deletion.lineEquiv sourceLine =
      ((componentRestrictionLineNaming (globalDeletion source).target
        (globalDeletion source).wellFormed
        {definition57ExactClusterTargetComponent source
          (globalDeletion source) cluster}).symm line).1 :=
    (globalDeletion source).deletion.lineEquiv.apply_symm_apply _
  rw [hsource] at hmap
  rw [hmap]
  rw [(globalDeletion target).deletion.lineEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- Reconstructed particle labels commute with the induced ambient
permutation through the canonical reconstruction-data isomorphism. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDataIso_label_eq
    {N ell : ℕ}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.Line) :
    ((definition57ExactClusterReconstructionMolecule target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        (labelBounds target) (labelInjective target)).lineLabelEquiv
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (definition57ExactCanonicalAmbientRealization source
          (labelBounds source) (labelInjective source))
        (definition57ExactCanonicalAmbientRealization target
          (labelBounds target) (labelInjective target))
        (((definition57ExactClusterReconstructionMolecule source
          (globalDeletion source) cluster
          (labelBounds source) (labelInjective source)).lineLabelEquiv
          line)).1 := by
  apply Subtype.ext
  change target.molecule.labels
      (definition57ExactClusterSourceLine target (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
          line)) =
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (definition57ExactCanonicalAmbientRealization source
        (labelBounds source) (labelInjective source))
      (definition57ExactCanonicalAmbientRealization target
        (labelBounds target) (labelInjective target))
      ⟨source.molecule.labels
        (definition57ExactClusterSourceLine source (globalDeletion source)
          cluster line), labelBounds source _⟩).1
  rw [show definition57ExactClusterSourceLine target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (definition57ExactClusterSourceLine source (globalDeletion source)
          cluster line) from
    witness.reconstructionDataIso_sourceLine cluster line]
  have h := definition57ExactEquation510InducedAmbientPermutation_lineLabel
    relabeling
    (definition57ExactCanonicalAmbientRealization source
      (labelBounds source) (labelInjective source))
    (definition57ExactCanonicalAmbientRealization target
      (labelBounds target) (labelInjective target))
    (definition57ExactClusterSourceLine source (globalDeletion source)
      cluster line)
  exact (congrArg Subtype.val h).symm

/-- A molecule-data isomorphism whose line labels commute with an ambient
permutation carries the source molecule's entire particle set onto the
target molecule's particle set. -/
theorem definition53OneLayerCMolecule_particleSet_eq_image_of_iso_label
    {N ell : ℕ}
    (source target : Definition53OneLayerCMolecule N ell)
    (iso : MoleculeDataIso source.data target.data)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (hlabel : ∀ line,
      target.particleLabel (iso.incidenceIso.lineEquiv line) =
        sigma (source.particleLabel line)) :
    target.particleSet = Finset.image sigma source.particleSet := by
  ext label
  constructor
  · intro hmem
    rcases target.lineLabelEquiv.surjective ⟨label, hmem⟩ with
      ⟨targetLine, htargetLine⟩
    let sourceLine := iso.incidenceIso.lineEquiv.symm targetLine
    refine Finset.mem_image.mpr ⟨source.particleLabel sourceLine,
      source.particleLabel_mem sourceLine, ?_⟩
    calc
      sigma (source.particleLabel sourceLine) =
          target.particleLabel targetLine := by
        rw [← hlabel sourceLine, Equiv.apply_symm_apply]
      _ = label := congrArg Subtype.val htargetLine
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨sourceLabel, hsource, hsigma⟩
    rcases source.lineLabelEquiv.surjective ⟨sourceLabel, hsource⟩ with
      ⟨sourceLine, hsourceLine⟩
    have heq : target.particleLabel
          (iso.incidenceIso.lineEquiv sourceLine) = label := by
      calc
        target.particleLabel (iso.incidenceIso.lineEquiv sourceLine) =
            sigma (source.particleLabel sourceLine) := hlabel sourceLine
        _ = sigma sourceLabel := congrArg sigma
          (congrArg Subtype.val hsourceLine)
        _ = label := hsigma
    rw [← heq]
    exact target.particleLabel_mem _

set_option maxHeartbeats 1000000 in
/-- The reconstructed target particle set is the image of the reconstructed
source particle set under the induced ambient permutation. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionDataIso_particleSet_eq
    {N ell : ℕ}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    (definition57ExactClusterReconstructionMolecule target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        (labelBounds target) (labelInjective target)).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (definition57ExactCanonicalAmbientRealization source
            (labelBounds source) (labelInjective source))
          (definition57ExactCanonicalAmbientRealization target
            (labelBounds target) (labelInjective target)))
        (definition57ExactClusterReconstructionMolecule source
          (globalDeletion source) cluster
          (labelBounds source) (labelInjective source)).particleSet :=
  definition53OneLayerCMolecule_particleSet_eq_image_of_iso_label
    (definition57ExactClusterReconstructionMolecule source
      (globalDeletion source) cluster
      (labelBounds source) (labelInjective source))
    (definition57ExactClusterReconstructionMolecule target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      (labelBounds target) (labelInjective target))
    (witness.reconstructionDataIso cluster)
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (definition57ExactCanonicalAmbientRealization source
        (labelBounds source) (labelInjective source))
      (definition57ExactCanonicalAmbientRealization target
        (labelBounds target) (labelInjective target)))
    (witness.reconstructionDataIso_label_eq labelBounds labelInjective
      cluster)

set_option maxHeartbeats 1000000 in
/-- Assemble the canonical cluster docking datum from one canonical docking
witness. -/
noncomputable def Definition57ExactCanonicalDockingWitness.clusterMoleculeDocking
    {N ell : ℕ}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    Definition57ExactEquation510ClusterMoleculeDocking
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective)
      relabeling cluster where
  iso := witness.reconstructionDataIso cluster
  particleSet_eq := witness.reconstructionDataIso_particleSet_eq
    labelBounds labelInjective cluster
  label_eq := witness.reconstructionDataIso_label_eq
    labelBounds labelInjective cluster

set_option maxHeartbeats 1000000 in
/-- Assemble the complete canonical cluster docking family from one
canonical docking witness for every order-preserving non-root relabeling. -/
noncomputable def definition57ExactCanonicalClusterMoleculeDockingFamily
    {N ell : ℕ}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (witness : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling) :
    ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (cluster : Definition57ExactCluster source.molecule),
      Definition57ExactEquation510ClusterMoleculeDocking
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
        relabeling cluster :=
  fun relabeling cluster ↦
    (witness relabeling).clusterMoleculeDocking
      labelBounds labelInjective cluster

end

end Boltzmann.HardSphere
