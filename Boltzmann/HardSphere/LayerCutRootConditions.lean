module

public import Boltzmann.Molecule.LayerCutExactOwnerFibers
public import Boltzmann.HardSphere.LayerCutOneLayerMolecule
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge

/-!
# Exact component-root and numerical conditions of actual temporal cuts

The original fixed-layer line-based carriers are explicitly equivalent to
the actual one-layer cut's complete Definition-5.7 edge-based carriers.
Component root incidence agrees exactly under those equivalences, with
original layer crossings becoming actual cut roots. Literal original labels
are unchanged. Component-cluster and cluster-particle caps are transported
only using already proved complete owner-fiber equivalences. Recollision,
forest, full F qualification and reassembly are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The original complete layer components are equivalent to the actual
cut's complete edge-based Definition-5.7 components, including empty lines. -/
def layerCutDefinition57ComponentEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.ExactLayerComponent layer ≃ Definition57ExactComponent (M.layerCut layer) :=
  (M.data.layerCutExactComponentEquiv M.wellFormed layer).trans
    (definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer)).symm

/-- The original exact layer clusters are equivalent to the actual cut's
complete edge-based deleted clusters, including all C-empty clusters. -/
def layerCutDefinition57ClusterEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.ExactLayerCluster layer ≃ Definition57ExactCluster (M.layerCut layer) :=
  (M.data.layerCutExactClusterEquiv M.wellFormed layer).trans
    (definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer)).symm

/-- Every original layer line retains its complete component owner through
the actual cut and the canonical single-layer source-carrier bridge. -/
@[simp] theorem layerCutDefinition57ComponentEquiv_componentOfLine
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (line : M.data.ExactLayerLine layer) :
    layerCutDefinition57ComponentEquiv M layer
        (M.data.exactLayerComponentOfLine layer line) =
      definition57ExactComponentOfLine (M.layerCut layer)
        (M.data.layerCutLineEquivIdentity layer line) := by
  apply (definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer)).injective
  change (definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer))
      ((definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer)).symm
        (M.data.layerCutExactComponentEquiv M.wellFormed layer
          (M.data.exactLayerComponentOfLine layer line))) = _
  rw [Equiv.apply_symm_apply, definition57320ComponentEquiv_componentOfLine,
    M.data.layerCutExactComponentEquiv_componentOfLine]
  rfl

/-- Every original layer line also retains its exact deleted-cluster owner. -/
@[simp] theorem layerCutDefinition57ClusterEquiv_clusterOfLine
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (line : M.data.ExactLayerLine layer) :
    layerCutDefinition57ClusterEquiv M layer
        (M.data.exactLayerClusterOfLine layer line) =
      definition57ExactClusterOfLine (M.layerCut layer)
        (M.data.layerCutLineEquivIdentity layer line) := by
  apply (definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer)).injective
  change (definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer))
      ((definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer)).symm
        (M.data.layerCutExactClusterEquiv M.wellFormed layer
          (M.data.exactLayerClusterOfLine layer line))) = _
  rw [Equiv.apply_symm_apply, definition57320ClusterEquiv_clusterOfLine,
    M.data.layerCutExactClusterEquiv_clusterOfLine]
  rfl

/-- Original fixed-layer component crossing incidence is exactly the
actual cut's source-facing component-root condition. No root-label
normalization or assumption that the component contains an atom is used. -/
theorem layerCut_componentsContainRoot_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (∀ component : M.data.ExactLayerComponent layer,
      ∃ line : M.data.ExactLayerLine layer,
        M.data.layers.LineCrossesAt line.1 layer ∧
          M.data.exactLayerComponentOfLine layer line = component) ↔
      ∀ component : Definition57ExactComponent (M.layerCut layer),
        Definition57ExactComponentContainsRoot (M.layerCut layer) component := by
  constructor
  · intro original component
    obtain ⟨line, crossing, owner⟩ := original
      ((layerCutDefinition57ComponentEquiv M layer).symm component)
    refine ⟨M.data.layerCutLineEquivIdentity layer line, ?_, ?_⟩
    · exact (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) line).mpr crossing
    · rw [← layerCutDefinition57ComponentEquiv_componentOfLine, owner,
        Equiv.apply_symm_apply]
  · intro cut component
    obtain ⟨namedLine, root, owner⟩ := cut
      (layerCutDefinition57ComponentEquiv M layer component)
    let line := (M.data.layerCutLineEquivIdentity layer).symm namedLine
    have naming : M.data.layerCutLineEquivIdentity layer line = namedLine :=
      (M.data.layerCutLineEquivIdentity layer).apply_symm_apply namedLine
    refine ⟨line, ?_, ?_⟩
    · apply (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) line).mp
      change (M.layerCut layer).data.layers.IsRootLine
        (M.data.layerCutLineEquivIdentity layer line)
      rwa [naming]
    · apply (layerCutDefinition57ComponentEquiv M layer).injective
      rw [layerCutDefinition57ComponentEquiv_componentOfLine, naming]
      exact owner

/-- A corresponding original layer cluster and actual Definition-5.7
cluster have equal particle numbers through both complete carrier bridges. -/
theorem layerCutDefinition57ClusterParticleNumber_map (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterParticleNumber layer cluster =
      definition57ExactClusterParticleNumber (M.layerCut layer)
        (layerCutDefinition57ClusterEquiv M layer cluster) := by
  rw [definition57320ClusterParticleNumber_map (layerCut_isSingleLayerAt M layer)]
  change _ = (M.layerCut layer).data.exactLayerClusterParticleNumber
    (M.layerCut layer).data.layers.bounds.top
    ((definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer))
      ((definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer)).symm
        (M.data.layerCutExactClusterEquiv M.wellFormed layer cluster)))
  rw [Equiv.apply_symm_apply]
  exact M.data.layerCutExactClusterParticleNumber_map M.wellFormed layer cluster

/-- A corresponding original layer component and actual Definition-5.7
component have equal cluster numbers through both complete carrier bridges. -/
theorem layerCutDefinition57ComponentClusterNumber_map (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (component : M.data.ExactLayerComponent layer) :
    M.data.exactLayerComponentClusterNumber layer component =
      definition57ExactComponentClusterNumber (M.layerCut layer)
        (layerCutDefinition57ComponentEquiv M layer component) := by
  rw [definition57320ComponentClusterNumber_map (layerCut_isSingleLayerAt M layer)]
  change _ = (M.layerCut layer).data.exactLayerComponentClusterNumber
    (M.layerCut layer).data.layers.bounds.top
    ((definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer))
      ((definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer)).symm
        (M.data.layerCutExactComponentEquiv M.wellFormed layer component)))
  rw [Equiv.apply_symm_apply]
  exact M.data.layerCutExactComponentClusterNumber_map M.wellFormed layer component

/-- The original strict per-component cluster cap bounds EVERY complete
Definition-5.7 component of the actual cut. No other qualification is asserted. -/
theorem layerCut_definition57ComponentClusterNumber_lt (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (cap : ℕ)
    (bound : ∀ component : M.data.ExactLayerComponent layer,
      M.data.exactLayerComponentClusterNumber layer component < cap) :
    ∀ component : Definition57ExactComponent (M.layerCut layer),
      definition57ExactComponentClusterNumber (M.layerCut layer) component < cap := by
  intro component
  obtain ⟨original, rfl⟩ := (layerCutDefinition57ComponentEquiv M layer).surjective component
  rw [← layerCutDefinition57ComponentClusterNumber_map]
  exact bound original

/-- The original per-cluster particle cap bounds EVERY exact Definition-5.7
cluster of the actual cut, including C-empty clusters. -/
theorem layerCut_definition57ClusterParticleNumber_le (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (cap : ℕ)
    (bound : ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterParticleNumber layer cluster ≤ cap) :
    ∀ cluster : Definition57ExactCluster (M.layerCut layer),
      definition57ExactClusterParticleNumber (M.layerCut layer) cluster ≤ cap := by
  intro cluster
  obtain ⟨original, rfl⟩ := (layerCutDefinition57ClusterEquiv M layer).surjective cluster
  rw [← layerCutDefinition57ClusterParticleNumber_map]
  exact bound original

private def layerAtomIncidentLine (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.ExactLayerLine layer :=
  let pair := data.incidence.bottomPortPair h.atomsHaveTwoBottomPorts atom.1
  data.exactLayerLineOfAtomOnLine h layer atom.1
    ((data.layers.mem_atomsAt layer atom.1).mp atom.2)
    (data.incidence.lineOfEdge (data.incidence.portEdge pair.first))
    (data.atomOnLine_lineOfEdge_portEdge pair.first_mem)

private theorem layerAtomIncidentLine_incident (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.incidence.AtomOnLine atom.1
      (layerAtomIncidentLine data h layer atom).1 := by
  exact data.atomOnLine_lineOfEdge_portEdge
    (data.incidence.bottomPortPair h.atomsHaveTwoBottomPorts atom.1).first_mem

private theorem layerAtomOwner_eq_of_incident (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer))
    (line : data.ExactLayerLine layer)
    (incident : data.incidence.AtomOnLine atom.1 line.1) :
    data.exactLayerComponentOfLine layer (layerAtomIncidentLine data h layer atom) =
      data.exactLayerComponentOfLine layer line := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨atom.1,
    (data.layers.mem_atomsAt layer atom.1).mp atom.2,
    layerAtomIncidentLine_incident data h layer atom, incident⟩

private theorem layerAtomOwner_eq_of_bondAdjacent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.AtomIn (data.layers.atomsAt layer))
    (adjacent : data.incidence.BondAdjacent first.1 second.1) :
    data.exactLayerComponentOfLine layer (layerAtomIncidentLine data h layer first) =
      data.exactLayerComponentOfLine layer (layerAtomIncidentLine data h layer second) := by
  have lineIncident {atom : data.incidence.Atom} {side : Side}
      {edge : data.incidence.Edge}
      (incident : data.incidence.EdgeAtAtomOnSide atom side edge) :
      data.incidence.AtomOnLine atom (data.incidence.lineOfEdge edge) := by
    obtain ⟨port, atAtom, _, atEdge⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff atom side edge).mp incident
    exact ⟨port, atAtom, congrArg data.incidence.lineOfEdge atEdge⟩
  have shared : ∃ edge : data.incidence.Edge,
      data.incidence.AtomOnLine first.1 (data.incidence.lineOfEdge edge) ∧
        data.incidence.AtomOnLine second.1 (data.incidence.lineOfEdge edge) := by
    rcases adjacent with ⟨edge, _, firstSide, secondSide⟩ | ⟨edge, _, secondSide, firstSide⟩
    · exact ⟨edge, lineIncident firstSide, lineIncident secondSide⟩
    · exact ⟨edge, lineIncident firstSide, lineIncident secondSide⟩
  obtain ⟨edge, firstIncident, secondIncident⟩ := shared
  let line := data.exactLayerLineOfAtomOnLine h layer first.1
    ((data.layers.mem_atomsAt layer first.1).mp first.2)
    (data.incidence.lineOfEdge edge) firstIncident
  exact (layerAtomOwner_eq_of_incident data h layer first line firstIncident).trans
    (layerAtomOwner_eq_of_incident data h layer second line secondIncident).symm

private theorem layerAtomOwner_eq_of_sameBondComponent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {first second : data.incidence.AtomIn (data.layers.atomsAt layer)}
    (connected : data.incidence.SameBondComponentWithin
      (data.layers.atomsAt layer) first second) :
    data.exactLayerComponentOfLine layer (layerAtomIncidentLine data h layer first) =
      data.exactLayerComponentOfLine layer (layerAtomIncidentLine data h layer second) := by
  induction connected with
  | rel first second adjacent =>
      exact layerAtomOwner_eq_of_bondAdjacent data h layer first second adjacent
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- Connection through the ORIGINAL selected layer atom set implies equal
owners in the complete exact layer-component carrier. Every intermediate
bond endpoint stays in that layer; no ambient connectivity converse is used. -/
theorem exactLayerComponentOfLine_eq_of_linesConnectedVia (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer)
    (connected : data.incidence.LinesConnectedVia (data.layers.atomsAt layer)
      first.1 second.1) :
    data.exactLayerComponentOfLine layer first =
      data.exactLayerComponentOfLine layer second := by
  obtain ⟨firstAtom, secondAtom, firstMember, secondMember,
    firstIncident, secondIncident, sameComponent⟩ := connected
  exact (layerAtomOwner_eq_of_incident data h layer
    ⟨firstAtom, firstMember⟩ first firstIncident).symm.trans
      ((layerAtomOwner_eq_of_sameBondComponent data h layer sameComponent).trans
        (layerAtomOwner_eq_of_incident data h layer
          ⟨secondAtom, secondMember⟩ second secondIncident))

/-- Original Definition 3.20(1b) proves that EVERY actual cut component
contains an intrinsic root, including components represented by empty lines. -/
theorem layerCut_componentsContainRoot_of_clauseB (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clause : M.data.Definition320ClauseBAt M.wellFormed layer) :
    ∀ component : Definition57ExactComponent (M.layerCut layer),
      Definition57ExactComponentContainsRoot (M.layerCut layer) component := by
  apply (layerCut_componentsContainRoot_iff M layer).mp
  intro component
  refine Quotient.inductionOn component ?_
  intro line
  rcases clause.1 line.1 line.2 with ⟨root, rootMember, connected⟩ | crossing
  · let rootLine : M.data.ExactLayerLine layer :=
      ⟨root, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer rootMember⟩
    exact ⟨rootLine, (M.data.layers.mem_linesCrossingAt layer root).mp rootMember,
      (exactLayerComponentOfLine_eq_of_linesConnectedVia
        M.data M.wellFormed layer line rootLine connected).symm⟩
  · exact ⟨line, (M.data.layers.mem_linesCrossingAt layer line.1).mp crossing, rfl⟩

/-- A genuine source-exact regular representative supplies the component
root condition of each actual temporal cut through its actual Clause (1b). -/
theorem layerCut_componentsContainRoot_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    ∀ component : Definition57ExactComponent (M.layerCut layer),
      Definition57ExactComponentContainsRoot (M.layerCut layer) component :=
  layerCut_componentsContainRoot_of_clauseB M layer
    (representative.2.2.2.2.1 layer)

/-- The two non-recollision numerical clauses of the original exact (1a)
hold for the actual cut's ORIGINAL Definition-5.7 carriers and literal cap.
The recollision clause is intentionally not included in this conclusion. -/
theorem layerCut_numericBounds_of_clauseA
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) :
    (∀ component : Definition57ExactComponent (M.layerCut layer),
      definition57ExactComponentClusterNumber (M.layerCut layer) component <
        parameters.clusterCap layer.1) ∧
    (∀ cluster : Definition57ExactCluster (M.layerCut layer),
      definition57ExactClusterParticleNumber (M.layerCut layer) cluster ≤
        parameters.clusterCap layer.1) :=
  ⟨layerCut_definition57ComponentClusterNumber_lt M layer
      (parameters.clusterCap layer.1) clause.2.1,
    layerCut_definition57ClusterParticleNumber_le M layer
      (parameters.clusterCap layer.1) (fun cluster => (clause.2.2 cluster).1)⟩

end

end Boltzmann.HardSphere
