module

public import Boltzmann.HardSphere.Section5ForestCreationTrace
public import Boltzmann.HardSphere.Section5RetainedComplementCBase
public import Boltzmann.HardSphere.Section5CreationChainBaseTransport
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526GluedCreationCertificate
public import Boltzmann.Molecule.ODeletionFullNormalization

/-!
# Construct the original bounded base and trace of a full forest molecule

Complete deletion exists on the paper's free-ended domain. Its genuine
reverse chain constructs the original overlap trace, and the existing exact
cluster-count identities recover the ORIGINAL particle and recollision
bounds on the constructed base. Realizability is a conclusion.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- Package a full physical label set on the original unbounded C-carrier. -/
def fullPhysicalCOfLabeled {N ell : ℕ}
    (M : Definition57OneLayerMolecule ell) (onlyC : M.molecule.data.IsCMolecule)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N) :
    Definition55FullPhysicalOneLayerCMolecule N ell := by
  let molecule : Definition53OneLayerCMolecule N ell := {
    data := M.molecule.data
    wellFormed := M.molecule.wellFormed
    isCMolecule := onlyC
    layer_positive := M.layer_positive
    lowestLayer_eq := M.lowestLayer_eq
    highestLayer_eq := M.highestLayer_eq
    particleSet := definition510Equation517LabeledMoleculeParticleSubset N M.molecule
    lineLabelEquiv := definition510Equation517LabeledMoleculeLineLabelEquiv M.molecule
      (by rw [labelsFull]) }
  refine ⟨⟨molecule, noLinks⟩, ?_⟩
  ext label
  change label ∈ definition510Equation517LabeledMoleculeParticleSubset N M.molecule ↔ label ∈ Finset.univ
  rw [mem_definition510Equation517LabeledMoleculeParticleSubset_iff, labelsFull]
  exact iff_of_true label.2 (Finset.mem_univ label)

/-- This packaging preserves all molecule fields and physical labels. -/
def fullPhysicalCOfLabeled_iso {N ell : ℕ}
    (M : Definition57OneLayerMolecule ell) (onlyC : M.molecule.data.IsCMolecule)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N) :
    PhysicalLabeledMoleculeIso M.molecule
      (definition510BaseLabeledMolecule (fullPhysicalCOfLabeled M onlyC noLinks labelsFull).toFullOneLayerCMolecule) where
  dataIso := MoleculeDataIso.refl _
  label_map _ := rfl

/-- A full physical molecule with an intrinsic auxiliary forest and the
printed cluster caps has an actual original trace from a bounded physical
C-base. Neither a base, deletion, selected overlap set nor trace is assumed. -/
theorem exists_fullForest_source_trace
    {N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell)
    (full : M.molecule.data.IsFull)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule) :
    ∃ (base : Definition510Equation525PhysicalBase N ell parameters)
      (target : LabeledMolecule)
      (_iso : PhysicalLabeledMoleculeIso M.molecule target)
      (G : Finset (Definition510PossibleOverlap (definition510Equation525PhysicalUnderlyingBase base)))
      (schedule : Definition510OverlapSchedule (definition510Equation525PhysicalUnderlyingBase base) G),
      Nonempty (Definition510CreationTrace (definition510Equation525PhysicalUnderlyingBase base) G schedule target) := by
  obtain ⟨deleted⟩ := allODeletedCMolecule_nonempty_of_isFull M.molecule.data M.molecule.wellFormed full
  let terminal := deleted.deletion.physicalLabeledTarget M.molecule
  let chain := Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChain deleted.deletion terminal.labels
  let originalIso : PhysicalLabeledMoleculeIso M.molecule
      (Boltzmann.HardSphere.AllODeletion.pullbackLabeledSource deleted.deletion terminal.labels) := {
    dataIso := MoleculeDataIso.refl _
    label_map := fun line => by
      change M.molecule.labels (deleted.deletion.lineEquiv.symm (deleted.deletion.lineEquiv line)) = _
      rw [Equiv.symm_apply_apply] }
  have terminalSingle := (chain.isSingleLayerAt_iff ell).mp
    (show Definition57IsSingleLayerAt ell
      (Boltzmann.HardSphere.AllODeletion.pullbackLabeledSource deleted.deletion terminal.labels) from
        ⟨M.lowestLayer_eq, M.highestLayer_eq⟩)
  let terminalLayer : Definition57OneLayerMolecule ell :=
    ⟨terminal, M.layer_positive, terminalSingle.1, terminalSingle.2⟩
  have terminalLabels : terminal.labels.labelSet = Finset.Icc 1 N :=
    chain.labelSet_eq_start.symm.trans (originalIso.labelSet_eq.trans labelsFull)
  have terminalNoLinks : terminal.data.incidence.linkCount = 0 :=
    chain.linkCount_eq_start.symm.trans noLinks
  let physical := fullPhysicalCOfLabeled terminalLayer deleted.isCMolecule terminalNoLinks terminalLabels
  let baseIso := fullPhysicalCOfLabeled_iso terminalLayer deleted.isCMolecule terminalNoLinks terminalLabels
  obtain ⟨target, targetIso, moved, _, _⟩ := chain.exists_transportBaseIso baseIso
  let iso := originalIso.trans targetIso
  have targetForest : Definition57ExactClusterGraphIsForest target :=
    iso.exactClusterGraphIsForest_iff.mpr forest
  obtain ⟨G, schedule, trace, _⟩ := exists_originalCreationTrace_of_forest
    physical.toFullOneLayerCMolecule moved targetForest
  have targetBounds := (iso.exactEveryClusterWithinBounds_iff parameters).mpr bounds
  have baseBounds : Definition55PhysicalAllComponentsBounded
      (Lambda := parameters.Lambda) (Gamma := parameters.Gamma) physical := by
    intro component
    let cluster := trace.baseClusterEquivTargetDeletedCluster component
    have particle := trace.targetExactClusterParticleNumber_eq_baseComponentParticleLineNumber cluster
    have recollision := trace.targetExactClusterRecollisionNumber_eq_baseComponentRecollisionNumber cluster
    rw [Equiv.symm_apply_apply] at particle recollision
    exact ⟨particle ▸ (targetBounds cluster).1, recollision ▸ (targetBounds cluster).2⟩
  exact ⟨⟨physical, baseBounds⟩, target, iso, G, schedule, ⟨trace⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
