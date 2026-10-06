module

public import Boltzmann.HardSphere.Section5CanonicalAmbientAllowedFactors
public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.Section5CanonicalOwnedPhysical
public import Boltzmann.HardSphere.Section5CanonicalRelabelPaperWeight
public import Boltzmann.HardSphere.Section5TopologicalPenroseFactorRelabel
public import Boltzmann.HardSphere.Section5RetainedWeightInputLocality
public import Mathlib.Logic.Equiv.Fintype

/-!
# Actual native owned-pair interaction under molecule data isomorphism

The actual C-base AL-prime factors need the original owned-edge interaction
after the component's root and nonroot labels are normalized. A finite
ambient permutation realizes the supplied data isomorphism on line labels.
Existing ambient relabeling, physical canonical reconstruction and native
locality transport the complete event, including its neutral off-BODY case.

Both ambient-to-native steps use Fubini and a good complementary slice.
The final target native conull set precedes all original raw edge pairs at
the fixed actual window. No claim about unordered AL-prime sets is made.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

local instance ownedDataIsoComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private def nativeOwnedEvent
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (left right : Definition57ExactClusterEdge M)
    (native : Configuration d M.molecule.data.incidence.lineCount) : Prop :=
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  edgeBundleInteraction hd positive Lambda Gamma tau
    ((canonicalProductCoordinates M bounds d).symm (native, 0))
    (canonicalOwnedEdgeBundle M boundary left) (canonicalOwnedEdgeBundle M boundary right)

private theorem native_readback
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (left right : Definition57ExactClusterEdge M) (initial : Definition51FullConfiguration d N) :
    nativeOwnedEvent M deleted bounds hd positive Lambda Gamma tau left right
        (canonicalPhysicalInput M bounds initial) ↔
      edgeBundleInteraction hd positive Lambda Gamma tau initial
        (canonicalOwnedEdgeBundle M
          (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective) left)
        (canonicalOwnedEdgeBundle M
          (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective) right) := by
  apply owned_interaction_local M _ hd positive Lambda Gamma tau
  intro label member
  obtain ⟨line, equal⟩ := (M.molecule.labels.mem_labelSet _).mp member
  have labelEq : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
  let chart := canonicalProductCoordinates M bounds d
  have read : canonicalPhysicalInput M bounds (chart.symm (canonicalPhysicalInput M bounds initial, 0)) =
      canonicalPhysicalInput M bounds initial :=
    (canonicalProductCoordinates_fst M bounds _).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  rw [← labelEq, ← canonicalPhysicalInput_line M bounds
    (chart.symm (canonicalPhysicalInput M bounds initial, 0)) line, read, canonicalPhysicalInput_line]

private theorem ae_native_ambient
    {d N K ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (firstBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 K)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ native : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ left right : Definition57ExactClusterEdge M,
        nativeOwnedEvent M deleted firstBounds hd positive Lambda Gamma tau left right native ↔
          nativeOwnedEvent M deleted secondBounds hd positive Lambda Gamma tau left right native := by
  let firstChart := canonicalProductCoordinates M firstBounds d
  let secondChart := canonicalProductCoordinates M secondBounds d
  let Complement := Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have pulled := ((canonicalProductCoordinates_measurePreserving M firstBounds d).symm firstChart).quasiMeasurePreserving.ae
    (ae_canonicalAmbient_ownedInteraction_allInputs M deleted firstBounds secondBounds hd positive Lambda Gamma)
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with native good
  obtain ⟨frozen, compare⟩ := good.exists
  let source := firstChart.symm (native, frozen)
  let target := secondChart.symm (native, 0)
  have sourceRead : canonicalPhysicalInput M firstBounds source = native :=
    (canonicalProductCoordinates_fst M firstBounds source).symm.trans (congrArg Prod.fst (firstChart.apply_symm_apply _))
  have targetRead : canonicalPhysicalInput M secondBounds target = native :=
    (canonicalProductCoordinates_fst M secondBounds target).symm.trans (congrArg Prod.fst (secondChart.apply_symm_apply _))
  have phases : ∀ line, target ⟨M.molecule.labels line, secondBounds line⟩ =
      source ⟨M.molecule.labels line, firstBounds line⟩ := by
    intro line
    rw [← canonicalPhysicalInput_line M secondBounds target line,
      ← canonicalPhysicalInput_line M firstBounds source line, targetRead, sourceRead]
  intro left right
  have equal := (native_readback M deleted firstBounds hd positive Lambda Gamma tau left right source).trans
    ((compare target phases left right tau).trans
      (native_readback M deleted secondBounds hd positive Lambda Gamma tau left right target).symm)
  simpa only [sourceRead, targetRead] using equal

private theorem ae_ambient_relabel
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    let firstBoundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    let renamed := canonicalRelabeledOneLayer M sigma
    let secondBoundary := canonicalRelabeledBoundary M sigma admissible deleted bounds
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ left right : Definition57ExactClusterEdge M,
        edgeBundleInteraction hd positive Lambda Gamma tau
            (fun label => initial (admissible.toParticleLabelPerm label))
            (canonicalOwnedEdgeBundle M firstBoundary left) (canonicalOwnedEdgeBundle M firstBoundary right) ↔
          edgeBundleInteraction hd positive Lambda Gamma tau initial
            (canonicalOwnedEdgeBundle renamed secondBoundary left) (canonicalOwnedEdgeBundle renamed secondBoundary right) := by
  let firstBoundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let renamed := canonicalRelabeledOneLayer M sigma
  let secondBoundary := canonicalRelabeledBoundary M sigma admissible deleted bounds
  have sets (cluster : Definition57ExactCluster M.molecule) :
      (secondBoundary.clusters.molecule cluster).particleSet =
        (firstBoundary.clusters.molecule cluster).particleSet.image admissible.toParticleLabelPerm :=
    section5ParticleSet_eq_of_labelMap
      (first := definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm (firstBoundary.clusters.molecule cluster))
      (second := secondBoundary.clusters.molecule cluster) (MoleculeDataIso.refl _) (fun _ => rfl)
  filter_upwards [ae_exists_edgeInteraction_relabel hd positive Lambda Gamma] with initial natural
  intro left right
  by_cases disjoint : Disjoint (firstBoundary.clusters.molecule left.1).particleSet
      (firstBoundary.clusters.molecule right.1).particleSet
  · let pair : Definition53DisjointMoleculePair N ell :=
      ⟨firstBoundary.clusters.molecule left.1, firstBoundary.clusters.molecule right.1, disjoint⟩
    let moved := definition53RelabelDisjointMoleculePair admissible.toParticleLabelPerm pair
    let firstEdge := canonicalOwnedRawEdge M firstBoundary left
    let secondEdge := canonicalOwnedRawEdge M firstBoundary right
    have event := natural admissible.toParticleLabelPerm ell pair tau firstEdge secondEdge
    have between :
        edgeBundleInteraction hd positive Lambda Gamma tau
            (fun label => initial (admissible.toParticleLabelPerm label))
            (canonicalOwnedEdgeBundle M firstBoundary left) (canonicalOwnedEdgeBundle M firstBoundary right) ↔
          edgeBundleInteraction hd positive Lambda Gamma tau initial
            ⟨moved.first, firstEdge⟩ ⟨moved.second, secondEdge⟩ := by
      constructor
      · rintro ⟨_, active⟩
        exact ⟨moved.particleSets_disjoint, event.mp active⟩
      · rintro ⟨_, active⟩
        exact ⟨disjoint, event.mpr active⟩
    exact between.trans (edgeBundleInteraction_iso hd positive Lambda Gamma tau initial
      (first := moved.first) (second := moved.second)
      (first' := secondBoundary.clusters.molecule left.1) (second' := secondBoundary.clusters.molecule right.1)
      (MoleculeDataIso.refl _) (fun _ => rfl) (MoleculeDataIso.refl _) (fun _ => rfl) firstEdge secondEdge)
  · constructor
    · rintro ⟨impossible, _⟩
      exact (disjoint impossible).elim
    · rintro ⟨impossible, _⟩
      change Disjoint (secondBoundary.clusters.molecule left.1).particleSet
        (secondBoundary.clusters.molecule right.1).particleSet at impossible
      rw [sets left.1, sets right.1] at impossible
      exact (disjoint ((Finset.disjoint_image admissible.toParticleLabelPerm.injective).mp impossible)).elim

private theorem ae_native_relabel
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ native : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ left right : Definition57ExactClusterEdge M,
        nativeOwnedEvent M deleted bounds hd positive Lambda Gamma tau left right native ↔
          nativeOwnedEvent (canonicalRelabeledOneLayer M sigma) deleted
            (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive Lambda Gamma tau left right native := by
  let renamed := canonicalRelabeledOneLayer M sigma
  let renamedBounds := canonicalRelabeled_labelBounds M sigma admissible bounds
  have nativeOnAmbient : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ left right : Definition57ExactClusterEdge M,
        nativeOwnedEvent M deleted bounds hd positive Lambda Gamma tau left right
            (canonicalPhysicalInput renamed renamedBounds initial) ↔
          nativeOwnedEvent renamed deleted renamedBounds hd positive Lambda Gamma tau left right
            (canonicalPhysicalInput renamed renamedBounds initial) := by
    filter_upwards [ae_ambient_relabel M sigma admissible deleted bounds hd positive Lambda Gamma tau]
      with initial compare
    intro left right
    exact (native_readback M deleted bounds hd positive Lambda Gamma tau left right
      (fun label => initial (admissible.toParticleLabelPerm label))).trans
        ((compare left right).trans (native_readback renamed deleted renamedBounds hd positive Lambda Gamma tau left right initial).symm)
  let chart := canonicalProductCoordinates renamed renamedBounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N renamed.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have pulled := ((canonicalProductCoordinates_measurePreserving renamed renamedBounds d).symm chart).quasiMeasurePreserving.ae
    nativeOnAmbient
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with native good
  obtain ⟨frozen, equal⟩ := good.exists
  have read : canonicalPhysicalInput renamed renamedBounds (chart.symm (native, frozen)) = native :=
    (canonicalProductCoordinates_fst renamed renamedBounds _).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  erw [read] at equal
  exact equal

private theorem common_native_physical
    {d P ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstDeletion : AllODeletedCMolecule first.molecule.data) (secondDeletion : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 P)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 P)
    (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (left right : Definition57ExactClusterEdge first)
    (native : Configuration d second.molecule.data.incidence.lineCount) :
    nativeOwnedEvent first firstDeletion firstBounds hd positive Lambda Gamma tau left right
        (iso.dataIso.configurationEquiv d native) ↔
      nativeOwnedEvent second secondDeletion secondBounds hd positive Lambda Gamma tau
        (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso left)
        (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso right) native := by
  let chart := canonicalProductCoordinates second secondBounds d
  let point := chart.symm (native, 0)
  have secondRead : canonicalPhysicalInput second secondBounds point = native :=
    (canonicalProductCoordinates_fst second secondBounds point).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  have firstRead : canonicalPhysicalInput first firstBounds point = iso.dataIso.configurationEquiv d native := by
    rw [canonicalPhysicalInput_physical firstBounds secondBounds iso point, secondRead]
  have equal := (native_readback first firstDeletion firstBounds hd positive Lambda Gamma tau left right point).trans
    ((canonicalPhysical_ownedPairInteraction_iff firstDeletion secondDeletion firstBounds secondBounds iso
      hd positive Lambda Gamma tau point left right).trans
      (native_readback second secondDeletion secondBounds hd positive Lambda Gamma tau
        (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso left)
        (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso right) point).symm)
  simpa only [firstRead, secondRead] using equal

/-- One target native conull set transports every original raw owned-edge
pair through the supplied data isomorphism, at the actual fixed window.
Physical names and root names may change; the full neutral extension is
preserved. This supplies individual AL-prime factors, not their ordering. -/
theorem ae_nativeOwnedPairInteraction_dataIso
    {d N K ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstDeletion : AllODeletedCMolecule first.molecule.data) (secondDeletion : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
    (iso : MoleculeDataIso first.molecule.data second.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    let firstBoundary := definition57ExactCanonicalCarrierBoundary_of_labels first firstDeletion firstBounds first.molecule.labels.injective
    let secondBoundary := definition57ExactCanonicalCarrierBoundary_of_labels second secondDeletion secondBounds second.molecule.labels.injective
    ∀ᵐ native : Configuration d second.molecule.data.incidence.lineCount ∂volume,
      ∀ left right : first.molecule.data.incidence.Edge,
        edgeBundleInteraction hd positive Lambda Gamma tau
            ((canonicalProductCoordinates first firstBounds d).symm (iso.configurationEquiv d native, 0))
            (canonicalOwnedEdgeBundle first firstBoundary (definition57ExactClusterEdgeOfRawEdge first left))
            (canonicalOwnedEdgeBundle first firstBoundary (definition57ExactClusterEdgeOfRawEdge first right)) ↔
          edgeBundleInteraction hd positive Lambda Gamma tau
            ((canonicalProductCoordinates second secondBounds d).symm (native, 0))
            (canonicalOwnedEdgeBundle second secondBoundary
              (definition57ExactClusterEdgeOfRawEdge second (iso.incidenceIso.edgeEquiv left)))
            (canonicalOwnedEdgeBundle second secondBoundary
              (definition57ExactClusterEdgeOfRawEdge second (iso.incidenceIso.edgeEquiv right))) := by
  have firstBound (line : first.molecule.data.incidence.Line) : first.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := firstBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have secondBound (line : second.molecule.data.incidence.Line) : second.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := secondBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  let sourceLabel : first.molecule.data.incidence.Line → Definition46ParticleLabel (N + K) :=
    fun line => ⟨first.molecule.labels line, firstBound line⟩
  let targetLabel : first.molecule.data.incidence.Line → Definition46ParticleLabel (N + K) :=
    fun line => ⟨second.molecule.labels (iso.incidenceIso.lineEquiv line), secondBound (iso.incidenceIso.lineEquiv line)⟩
  have sourceInjective : Function.Injective sourceLabel := by
    intro left right equal
    exact first.molecule.labels.injective (congrArg Subtype.val equal)
  have targetInjective : Function.Injective targetLabel := by
    intro left right equal
    exact iso.incidenceIso.lineEquiv.injective (second.molecule.labels.injective (congrArg Subtype.val equal))
  obtain ⟨ambient, names⟩ := Equiv.Perm.exists_extending_pair sourceLabel targetLabel sourceInjective targetInjective
  let sigma : Equiv.Perm ℕ := ambient.extendSubtype
  have admissible : Definition537AmbientNormalizationPermutation (N + K) 0 sigma := {
    fixes_root := by intro label member; have bound := Finset.mem_Icc.mp member; omega
    maps_bound := fun label member => Equiv.extendSubtype_mem ambient label member }
  let renamed := canonicalRelabeledOneLayer first sigma
  let renamedBounds := canonicalRelabeled_labelBounds first sigma admissible firstBound
  let physical : PhysicalLabeledMoleculeIso renamed.molecule second.molecule := {
    dataIso := iso
    label_map := by
      intro line
      change second.molecule.labels (iso.incidenceIso.lineEquiv line) = sigma (first.molecule.labels line)
      exact ((Equiv.extendSubtype_apply_of_mem ambient (first.molecule.labels line) (firstBound line)).trans
        (congrArg Subtype.val (names line))).symm }
  have preserving : MeasurePreserving (iso.configurationEquiv d) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d) iso.lineFinEquiv.symm using 1
    funext initial particle
    simpa only [MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply iso.lineFinEquiv.symm
        (β := fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d)
        initial (iso.lineFinEquiv particle)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_native_ambient first firstDeletion firstBounds firstBound hd positive Lambda Gamma tau),
    preserving.quasiMeasurePreserving.ae
      (ae_native_relabel first sigma admissible firstDeletion firstBound hd positive Lambda Gamma tau),
    ae_native_ambient second secondDeletion secondBounds secondBound hd positive Lambda Gamma tau]
    with native firstAmbient relabeled secondAmbient
  intro left right
  have compared := common_native_physical (first := renamed) (second := second)
    firstDeletion secondDeletion renamedBounds secondBound physical hd positive Lambda Gamma tau
    (definition57ExactClusterEdgeOfRawEdge renamed left) (definition57ExactClusterEdgeOfRawEdge renamed right) native
  rw [definition57ExactClusterEdgeEquiv_ofRawEdge, definition57ExactClusterEdgeEquiv_ofRawEdge] at compared
  exact (firstAmbient (definition57ExactClusterEdgeOfRawEdge first left) (definition57ExactClusterEdgeOfRawEdge first right)).trans
    ((relabeled (definition57ExactClusterEdgeOfRawEdge first left) (definition57ExactClusterEdgeOfRawEdge first right)).trans
      (compared.trans (secondAmbient (definition57ExactClusterEdgeOfRawEdge second (iso.incidenceIso.edgeEquiv left))
        (definition57ExactClusterEdgeOfRawEdge second (iso.incidenceIso.edgeEquiv right))).symm))

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
