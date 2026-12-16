module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixInitialLinks

/-!
# An explicit ambient-layer completion of the parsed atom submolecule

The all-particle raw prefix is completed by retaining the ambient physical
layer bounds, each retained atom's original layer, every line's original
lifespan, and the actually transported initial links. Each well-formedness
clause is proved from source laws and the recursive parse.

This is one EXPLICIT Definition 8.1 completion, not a claim that its layer
bounds are those of an arbitrary incoming physical observation. In
particular no horizon, event-time assignment, trajectory-piece bijection
or topological-reduction certificate is asserted by this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}
  {labels : NormalizedLineLabeling data.incidence}
  {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}

/-- Explicitly keep the original bounds and line lifespans, pulling atom
layers back through the literal retained atom equivalence. This is not a
claim about the layer count of a shorter physical observation window. -/
abbrev ambientLayers (data : MoleculeData) (completed : AtomSubmolecule data) :
    LayerData (incidence data completed) where
  bounds := data.layers.bounds
  atomLayer atom := data.layers.atomLayer ((atomNaming data completed).symm atom).1
  startLayer := data.layers.startLayer
  finishLayer := data.layers.finishLayer

/-- Parent-step reflection and exact atom/line incidence prove the
ambient-layer completion's monotonicity and actual lifespan containment. -/
theorem ambientLayersWellFormed (source : data.layers.WellFormed) :
    (ambientLayers data completed).WellFormed := by
  constructor
  · intro parent child step
    exact source.parentLayersMonotone (parent_reflects step)
  · intro atom line incident
    obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
    have original := source.atomsWithinLifespans ((atomOnLine_naming_iff retained line).mp incident)
    simpa only [ambientLayers, Equiv.symm_apply_apply] using original

/-- The transported unordered initial links satisfy their genuine start
layer and extensionality laws for this explicit ambient-layer completion. -/
theorem initialLinks_ambientLayersWellFormed
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (source : data.links.WellFormed data.layers) :
    (initialLinks parsed hpath acyclic).WellFormed (ambientLayers data completed) := by
  refine ⟨initialLinks_linkEnds_injective parsed hpath acyclic source.linkEnds_injective,
    source.ellLo_eq_one, ?_⟩
  intro link named incident
  obtain ⟨endEdge, rfl⟩ := (bottomEndEquiv parsed hpath acyclic).surjective named
  have mapped : bottomEndEquiv parsed hpath acyclic endEdge ∈
      Sym2.map (bottomEndEquiv parsed hpath acyclic) (data.links.linkEnds link) := by
    simpa only [InitialLinkData.EndIncident, initialLinks_linkEnds_map] using incident
  obtain ⟨original, originalIncident, equal⟩ := Sym2.mem_map.mp mapped
  have same := (bottomEndEquiv parsed hpath acyclic).injective equal
  have sourceIncident : data.links.EndIncident link endEdge := same ▸ originalIncident
  change (data.layers.startLayer
    ((incidence data completed).lineOfEdge (bottomEndEquiv parsed hpath acyclic endEdge).1)).1 = 1
  rw [lineOfEdge_bottomEndEquiv]
  exact source.endpoints_start_at_one link endEdge sourceIncident

/-- A concrete all-particle atom-induced molecule with unchanged AMBIENT
layer bounds and lifespans, and exactly transported original initial links. -/
def ambientLayerMolecule
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic) :
    MoleculeData where
  incidence := incidence data completed
  layers := ambientLayers data completed
  links := initialLinks parsed hpath acyclic

/-- All six original molecule well-formedness clauses are proved for the
explicit ambient-layer completion; no target certificate is an input. -/
theorem ambientLayerMoleculeWellFormed
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) :
    (ambientLayerMolecule parsed source.linePathWellFormed source.parentAcyclic).WellFormed where
  linePathWellFormed := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
  atomsHaveTwoTopPorts := atomsHaveTwoTopPorts source.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := atomsHaveTwoBottomPorts source.atomsHaveTwoBottomPorts
  parentAcyclic := parentAcyclic source.parentAcyclic
  layerWellFormed := ambientLayersWellFormed source.layerWellFormed
  initialLinkWellFormed := initialLinks_ambientLayersWellFormed parsed source.linePathWellFormed
    source.parentAcyclic source.initialLinkWellFormed

/-- The actual parse inserts only C-atoms, so this constructed molecule
is a C-molecule, not merely a molecule with a collision-count bound. -/
theorem ambientLayerMolecule_isCMolecule
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic) :
    (ambientLayerMolecule parsed hpath acyclic).IsCMolecule := by
  intro atom
  obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
  exact (atomKind_naming retained).trans (parsed.atomKind_eq_C_of_mem retained.2)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
