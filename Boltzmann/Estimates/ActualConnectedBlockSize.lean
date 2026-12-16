module

public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.Definition57ExactCollisionAtomsBound
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.RootedPenroseRetainedRepresentative
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.DisjointUnionComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local atom size from the original clauses (1a) and (1c)

Locked arXiv:2408.07818v3, printed90--94, Proposition9.8 and (9.97).
Only one complete component of an actual physical layer is restricted.
Its exact deleted-cluster count is bounded by the ORIGINAL cluster cap;
cluster line fibers give at most Lambda^2 lines. The existing collision
bound gives at most Lambda^2*(1+Gamma) C-atoms, while the actual auxiliary
forest gives at most Lambda O-atoms. Thus every connected surviving block
has at most Lambda^2*(1+Gamma)+Lambda atoms, without Clause (1b), a root
particle cap, or a bound on the total number of components or atoms.

The public block carrier is the native actual layer cut. Its atom naming
is the existing literal original selected-layer naming; no molecule or
counting representation is introduced. Empty blocks and atom-free complete
components are included. In particular isolated empty lines are never
identified with atoms or removed from the source's component carrier.
The last theorem only converts this explicit LOCAL numerical cap to an
arbitrary real-power scale, as required by the existing factorial consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualConnectedBlockSize

open Classical Boltzmann.HardSphere ComponentRestrictionConstruction
open scoped BigOperators

noncomputable section

private theorem line_count_le_cluster_count_mul
    (M : LabeledMolecule) (cap : ℕ)
    (bounded : ∀ cluster : Definition57ExactCluster M,
      definition57ExactClusterParticleNumber M cluster ≤ cap) :
    M.data.incidence.lineCount ≤ Fintype.card (Definition57ExactCluster M) * cap := by
  let owner := M.data.incidence.deletedClusterOfLine M.wellFormed.lineEndWellFormed
  calc
    M.data.incidence.lineCount = Fintype.card M.data.incidence.Line := Identity.card.symm
    _ = Fintype.card (Σ cluster : Definition57ExactCluster M,
        {line : M.data.incidence.Line // owner line = cluster}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv owner)).symm
    _ = ∑ cluster : Definition57ExactCluster M,
        Fintype.card (DeletedClusterLine M.data.incidence
          M.wellFormed.lineEndWellFormed cluster) := Fintype.card_sigma
    _ ≤ ∑ _cluster : Definition57ExactCluster M, cap := by
      apply Finset.sum_le_sum
      intro cluster _
      rw [← definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
      exact bounded cluster
    _ = _ := by simp

private theorem atom_count_eq_collision_add_overlap (M : RawIncidence) :
    M.atomCount = M.collisionAtoms.card + M.overlapAtoms.card := by
  have disjoint : Disjoint M.collisionAtoms M.overlapAtoms := by
    apply Finset.disjoint_left.mpr
    intro atom collision overlap
    have first := (M.mem_collisionAtoms atom).mp collision
    have second := (M.mem_overlapAtoms atom).mp overlap
    rw [first] at second
    contradiction
  rw [← M.card_atomFinset, ← M.atomKind_partition,
    Finset.card_union_of_disjoint disjoint]

private theorem component_atom_count_le
    (M : LabeledMolecule) (parameters : Definition57Parameters)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M)
    (forest : Definition57ExactClusterGraphIsForest M)
    (component : Definition57ExactComponent M)
    (clusterCount : definition57ExactComponentClusterNumber M component ≤ parameters.Lambda) :
    (M.data.atomsInMoleculeComponents {component}).card ≤
      parameters.Lambda ^ 2 * (1 + parameters.Gamma) + parameters.Lambda := by
  let R := canonicalComponentRestrictionLabeledMolecule M {component}
  let realization := canonicalComponentRestrictionRealization M.wellFormed {component}
  have targetBounds : Definition57ExactEveryClusterWithinBounds parameters R := by
    intro cluster
    let selected := realization.deletedClusterEquivSelectedSource cluster
    have source := clusterBounds selected.1
    constructor
    · have equality : definition57ExactClusterParticleNumber R cluster =
          definition57ExactClusterParticleNumber M selected.1 := by
        rw [definition57ExactClusterParticleNumber_eq_card_deletedClusterLine,
          definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
        exact realization.card_deletedClusterLine_eq_selectedSource cluster
      exact equality ▸ source.1
    · have equality : definition57ExactClusterRecollisionNumber R cluster =
          definition57ExactClusterRecollisionNumber M selected.1 := by
        rw [definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber,
          definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber]
        exact realization.deletedClusterRecollisionNumber_eq_selectedSource cluster
      exact equality ▸ source.2
  have targetForest : Definition57ExactClusterGraphIsForest R :=
    realization.deletedClusterGraph_isForest_of_source forest
  let fiber : ComponentRestrictionDeletedCluster M.data {component} ≃
      DeletedClusterInComponent M.data.incidence component :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_singleton
  have targetClusterCount : Fintype.card (Definition57ExactCluster R) ≤ parameters.Lambda := by
    calc
      _ = Fintype.card (ComponentRestrictionDeletedCluster M.data {component}) :=
        realization.card_deletedCluster_eq_card_selected
      _ = Fintype.card (DeletedClusterInComponent M.data.incidence component) :=
        Fintype.card_congr fiber
      _ = definition57ExactComponentClusterNumber M component :=
        (definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber M component).symm
      _ ≤ _ := clusterCount
  have lines : R.data.incidence.lineCount ≤ parameters.Lambda ^ 2 := by
    calc
      _ ≤ Fintype.card (Definition57ExactCluster R) * parameters.Lambda :=
        line_count_le_cluster_count_mul R parameters.Lambda (fun cluster => (targetBounds cluster).1)
      _ ≤ parameters.Lambda * parameters.Lambda :=
        Nat.mul_le_mul_right _ targetClusterCount
      _ = _ := (sq _).symm
  have collision := collisionAtoms_card_le_of_definition57ExactEveryClusterWithinBounds
    parameters R targetBounds
  have overlaps : R.data.incidence.overlapAtoms.card ≤ parameters.Lambda := by
    let graph := R.data.incidence.deletedClusterGraph R.wellFormed.atomsHaveTwoBottomPorts
    have cardinal := Fintype.card_congr (Equiv.ofBijective graph.rootedForestMap targetForest)
    rw [Fintype.card_sum, R.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
      at cardinal
    change Fintype.card (Definition57ExactCluster R) =
      R.data.incidence.overlapAtoms.card + Fintype.card graph.Component at cardinal
    omega
  have atoms : R.data.incidence.atomCount = (M.data.atomsInMoleculeComponents {component}).card := by
    calc
      _ = Fintype.card R.data.incidence.Atom := Identity.card.symm
      _ = Fintype.card (ComponentRestrictionAtom M.data {component}) :=
        (Fintype.card_congr realization.atomEquiv).symm
      _ = _ := Fintype.card_coe _
  rw [← atoms, atom_count_eq_collision_add_overlap]
  exact Nat.add_le_add (collision.trans (Nat.mul_le_mul_right _ lines)) overlaps

/-- Each complete component of the ACTUAL layer cut has a local atom cap
from precisely the original clauses (1a) and (1c), including atom-free components. -/
theorem card_actual_layer_component_le
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (component : (M.layerCut layer).data.incidence.MoleculeComponent) :
    ((M.layerCut layer).data.atomsInMoleculeComponents {component}).card ≤
      parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
        parameters.clusterCap layer.1 := by
  exact component_atom_count_le (M.layerCut layer)
    (layerCutDefinition57Parameters parameters layer.1)
    (layerCut_clusterBounds_of_clauseA parameters M layer clauseA)
    ((layerCut_definition57ClusterGraphForest_iff M layer).mpr clauseC) component
    (Nat.le_of_lt ((layerCut_numericBounds_of_clauseA parameters M layer clauseA).1 component))

private theorem component_owner_eq_of_parent
    (M : RawIncidence) (bottom : M.AtomsHaveTwoBottomPorts)
    {parent child : M.Atom} (relation : M.Parent parent child) :
    M.moleculeComponentOfAtom bottom parent = M.moleculeComponentOfAtom bottom child := by
  obtain ⟨edge, _, first, second⟩ := relation
  exact (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    bottom parent .bottom edge first).symm.trans
      (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence bottom child .top edge second)

/-- Connectivity locates a surviving native block in one original complete
layer component. No full-layer atom bound or surviving-forest assumption is used. -/
theorem card_connected_actual_layer_block_le
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (block : Finset (M.layerCut layer).data.incidence.Atom)
    (connected : ((M.layerCut layer).data.incidence.bondSimpleGraph block).Preconnected) :
    block.card ≤ parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
      parameters.clusterCap layer.1 := by
  by_cases empty : block = ∅
  · simp only [empty, Finset.card_empty, Nat.zero_le]
  obtain ⟨root, rootMember⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let N := (M.layerCut layer).data.incidence
  let bottom := (M.layerCut layer).wellFormed.atomsHaveTwoBottomPorts
  let component := N.moleculeComponentOfAtom bottom root
  have subset : block ⊆ (M.layerCut layer).data.atomsInMoleculeComponents {component} := by
    intro atom member
    have path := (N.bondSimpleGraph_reachable_iff block ⟨root, rootMember⟩ ⟨atom, member⟩).mp
      (connected ⟨root, rootMember⟩ ⟨atom, member⟩)
    have preserves (first second : N.AtomIn block)
        (chain : N.SameBondComponentWithin block first second) :
        N.moleculeComponentOfAtom bottom first.1 = N.moleculeComponentOfAtom bottom second.1 := by
      induction chain with
      | rel first second adjacency =>
          rcases adjacency with forward | backward
          · exact component_owner_eq_of_parent N bottom forward
          · exact (component_owner_eq_of_parent N bottom backward).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have owner : N.moleculeComponentOfAtom bottom root = N.moleculeComponentOfAtom bottom atom :=
      preserves ⟨root, rootMember⟩ ⟨atom, member⟩ path
    let pair := N.bottomPortPair bottom atom
    rw [(M.layerCut layer).data.mem_atomsInMoleculeComponents_iff]
    refine ⟨N.portEdge pair.first, .bottom, ?_,
      N.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
    change N.moleculeComponentOfEdge (N.portEdge pair.first) ∈ {component}
    exact Finset.mem_singleton.mpr owner.symm
  exact (Finset.card_le_card subset).trans
    (card_actual_layer_component_le M parameters layer clauseA clauseC component)

/-- The real-power input to the EXISTING per-block factorial cancellation.
The scale assumption concerns the explicit source cap, not global atomCount. -/
theorem card_connected_actual_layer_block_le_real_power
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (block : Finset (M.layerCut layer).data.incidence.Atom)
    (connected : ((M.layerCut layer).data.incidence.bondSimpleGraph block).Preconnected)
    (L K : ℝ)
    (scale : ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
      parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K) :
    (block.card : ℝ) ≤ L ^ K := by
  have bound := card_connected_actual_layer_block_le M parameters layer clauseA clauseC block connected
  have cast : (block.card : ℝ) ≤
      ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
        parameters.clusterCap layer.1 : ℕ) : ℝ) := by exact_mod_cast bound
  exact cast.trans scale

end

end Boltzmann.Molecule.ActualConnectedBlockSize
