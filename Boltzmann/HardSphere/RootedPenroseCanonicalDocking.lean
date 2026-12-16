module

public import Boltzmann.HardSphere.ClusterExpansionCanonicalComponentBridge
public import Boltzmann.HardSphere.RootedPenroseCreationDeletion
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary

/-!
# The canonical carrier boundary at creation-trace molecules

A Proposition-5.10 creation trace supplies everything the canonical
per-molecule carrier boundary consumes: its reverse deletion is a concrete
all-O-deletion realization whose target is literally the base C-molecule,
and the physical labels of the created molecule are the base labels of the
transported lines, hence bounded by the ambient particle number and
injective.  Consequently every creation-trace molecule has an
unconditional canonical equation-(5.10) carrier boundary, and every exact
cluster of such a molecule is reconstructible outright.

The reconstructed cluster carrier at the trace deletion is definitionally
the canonical component restriction of the base itself, which is the
data-level docking point between the Lemma-5.5 canonical component family
over the base and the equation-(5.10) reconstruction family of the
created molecule.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  (M : Definition57OneLayerMolecule ell)
  (trace : Definition510CreationTrace base G schedule M.molecule)

include trace in
/-- The labels of a creation-trace molecule are ambient labels of the
base, hence within the ambient particle range. -/
theorem definition510CreationTrace_labelBounds
    (line : M.molecule.data.incidence.Line) :
    M.molecule.labels line ∈ Finset.Icc 1 N := by
  rw [trace.label_allODeletion_lineEquiv line]
  exact (base.1.lineLabelEquiv (trace.allODeletion.lineEquiv line)).1.2

include trace in
/-- The labels of a creation-trace molecule are injective: they factor the
injective base labeling through the reverse-deletion line equivalence. -/
theorem definition510CreationTrace_labelInjective :
    Function.Injective M.molecule.labels := by
  intro first second heq
  rw [trace.label_allODeletion_lineEquiv first,
    trace.label_allODeletion_lineEquiv second] at heq
  exact trace.allODeletion.lineEquiv.injective
    ((definition510BaseLineLabeling base).toEmbedding.injective heq)

/-- The unconditional canonical equation-(5.10) carrier boundary of a
creation-trace molecule. -/
def definition510CreationTrace_carrierBoundary :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary_of_labels M
    trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace)
    (definition510CreationTrace_labelInjective M trace)

include trace in
/-- Every exact cluster of a creation-trace molecule is reconstructible
outright. -/
theorem definition510CreationTrace_isReconstructible
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  definition57ExactClusterIsReconstructible_of_labels M
    trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace)
    (definition510CreationTrace_labelInjective M trace) cluster

/-- A one-layer C-molecule's particle set is the image of its particle
labels: the label equivalence is onto the subset labels. -/
theorem definition53OneLayerCMolecule_particleSet_eq_image
    {N₀ ell₀ : ℕ} (molecule : Definition53OneLayerCMolecule N₀ ell₀) :
    molecule.particleSet =
      Finset.image molecule.particleLabel Finset.univ := by
  ext label
  constructor
  · intro hmem
    rcases molecule.lineLabelEquiv.surjective ⟨label, hmem⟩ with
      ⟨line, hline⟩
    exact Finset.mem_image.mpr
      ⟨line, Finset.mem_univ _, congrArg Subtype.val hline⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨line, -, rfl⟩
    exact (molecule.lineLabelEquiv line).2

/-- Extensionality for one-layer C-molecules: equal underlying data and
pointwise-equal particle labels determine the molecule, because the
particle set is the image of the labels and the certificates are
propositions. -/
theorem definition53OneLayerCMolecule_ext
    {N₀ ell₀ : ℕ} {first second : Definition53OneLayerCMolecule N₀ ell₀}
    (hdata : first.data = second.data)
    (hlabel : ∀ line : first.data.incidence.Line,
      first.particleLabel line =
        second.particleLabel
          (cast (congrArg (fun data => data.incidence.Line) hdata) line)) :
    first = second := by
  obtain ⟨dataF, wfF, isCF, lpF, loF, hiF, setF, lleF⟩ := first
  obtain ⟨dataS, wfS, isCS, lpS, loS, hiS, setS, lleS⟩ := second
  dsimp only at hdata
  subst hdata
  simp only [cast_eq] at hlabel
  dsimp only [Definition53OneLayerCMolecule.particleLabel] at hlabel
  have hset : setF = setS := by
    ext label
    constructor
    · intro hmem
      rcases lleF.surjective ⟨label, hmem⟩ with ⟨line, hline⟩
      have hvalue : (lleS line).1 = label := by
        rw [← hlabel line, hline]
      exact hvalue ▸ (lleS line).2
    · intro hmem
      rcases lleS.surjective ⟨label, hmem⟩ with ⟨line, hline⟩
      have hvalue : (lleF line).1 = label := by
        rw [hlabel line, hline]
      exact hvalue ▸ (lleF line).2
  subst hset
  have hlle : lleF = lleS := by
    apply Equiv.ext
    intro line
    exact Subtype.ext (hlabel line)
  subst hlle
  rfl

include trace in
/-- The reconstructed cluster molecule at the trace deletion is literally
the canonical component molecule of the base at the cluster's target
component: the full molecule-level docking of the equation-(5.10)
reconstruction with the Lemma-5.5 canonical components. -/
theorem definition510CreationTrace_reconstructionMolecule_eq
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterReconstructionMolecule M
        trace.allODeletedCMolecule cluster
        (definition510CreationTrace_labelBounds M trace)
        (definition510CreationTrace_labelInjective M trace) =
      definition55CanonicalComponentMolecule base
        (definition57ExactClusterTargetComponent M
          trace.allODeletedCMolecule cluster) := by
  refine definition53OneLayerCMolecule_ext ?_ ?_
  · rfl
  intro line
  apply Subtype.ext
  show M.molecule.labels
      (definition57ExactClusterSourceLine M
        trace.allODeletedCMolecule cluster line) =
    (definition55CanonicalComponentLabel base
      (definition57ExactClusterTargetComponent M
        trace.allODeletedCMolecule cluster) line).1
  rw [trace.label_allODeletion_lineEquiv]
  exact congrArg (fun l => (base.1.lineLabelEquiv l).1.1)
    (Equiv.apply_symm_apply trace.allODeletion.lineEquiv _)

/-- The exact clusters of a creation-trace molecule are the connected
components of the base: the deletion chain transports the cluster
quotient, and on the C-molecule base clusters are components. -/
def definition510CreationTrace_clusterComponentEquiv :
    Definition57ExactCluster M.molecule ≃
      base.1.data.incidence.MoleculeComponent :=
  (definition57AllODeletionClusterEquiv trace.allODeletion).trans
    base.1.isCMolecule.deletedClusterEquivMoleculeComponent

/-- The reconstruction's selected target component is the value of the
cluster-component correspondence. -/
theorem definition510CreationTrace_targetComponent_eq
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterTargetComponent M
        trace.allODeletedCMolecule cluster =
      definition510CreationTrace_clusterComponentEquiv M trace cluster :=
  rfl

include trace in
/-- Component-indexed form of the molecule-level docking: the cluster
selected by a base component reconstructs to exactly the canonical
component molecule of that component. -/
theorem definition510CreationTrace_reconstructionMolecule_component
    (component : base.1.data.incidence.MoleculeComponent) :
    definition57ExactClusterReconstructionMolecule M
        trace.allODeletedCMolecule
        ((definition510CreationTrace_clusterComponentEquiv
          M trace).symm component)
        (definition510CreationTrace_labelBounds M trace)
        (definition510CreationTrace_labelInjective M trace) =
      definition55CanonicalComponentMolecule base component := by
  rw [definition510CreationTrace_reconstructionMolecule_eq M trace,
    definition510CreationTrace_targetComponent_eq M trace,
    Equiv.apply_symm_apply]

/-- The reconstructed cluster carrier at the trace deletion is
definitionally the canonical component restriction of the base itself:
the data-level docking of the equation-(5.10) reconstruction with the
Lemma-5.5 canonical components of the base. -/
theorem definition510CreationTrace_reconstructionData_eq
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterReconstructionData M
        trace.allODeletedCMolecule cluster =
      componentRestrictionData base.1.data base.1.wellFormed
        {definition57ExactClusterTargetComponent M
          trace.allODeletedCMolecule cluster} :=
  rfl

end

/-- The canonical component molecule's carrier is literally the
canonical component restriction of the base data. -/
theorem definition55CanonicalComponentMolecule_data_eq
    {N ell : ℕ} (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    (definition55CanonicalComponentMolecule ambient component).data =
      componentRestrictionData ambient.1.data ambient.1.wellFormed
        {component} :=
  rfl

/-- The canonical component molecule's particle labels read the base
labels through the canonical restriction naming. -/
theorem definition55CanonicalComponentMolecule_particleLabel_eq
    {N ell : ℕ} (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent)
    (line : (componentRestrictionData ambient.1.data
      ambient.1.wellFormed {component}).incidence.Line) :
    (definition55CanonicalComponentMolecule ambient
        component).particleLabel line =
      ambient.1.particleLabel
        ((componentRestrictionLineNaming ambient.1.data
          ambient.1.wellFormed {component}).symm line).1 :=
  rfl

end Boltzmann.HardSphere
