module

public import Boltzmann.Molecule.Section14TreeClusterRanks
public import Boltzmann.HardSphere.AlexanderSourceComponentCarriers
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Definition 14.1: the original auxiliary graph of a tree is a forest

The C-only line components are the actual all-O-deleted clusters. Complete
molecule connectivity gives one component of the original auxiliary graph.
Its rank is #O - #clusters + 1; nonnegativity of the C-only line graph rank
and the derived particle count force this to be zero. The existing exact
single-layer bridge then supplies Definition 3.20's auxiliary forest clause.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Boltzmann.Combinatorics

noncomputable section

private theorem atom_kind_partition (M : RawIncidence) :
    Fintype.card M.CAtom + Fintype.card M.OAtom = M.atomCount := by
  have notC (atom : M.Atom) : (¬ M.atomKind atom = .C) ↔ M.atomKind atom = .O := by
    cases M.atomKind atom <;> simp
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun atom : M.Atom => M.atomKind atom = .C)
  simpa only [notC, ← Fintype.card_subtype, Finset.card_univ, Identity.card] using partition

/-- Zero original recollision number and complete original connectivity
produce the literal auxiliary-graph forest, including mixed C/O trees. -/
theorem section14_tree_deleted_cluster_forest (M : LabeledMolecule)
    (root : M.data.incidence.Line)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0) :
    (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).IsForest := by
  let raw := M.data.incidence
  let graph := raw.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have edgeOwner (edge : raw.Edge) : raw.moleculeComponentOfEdge edge =
      HardSphere.definition57ExactComponentOfLine M root :=
    (raw.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ edge rfl).trans (connected _).symm
  letI : Subsingleton raw.MoleculeComponent := ⟨by
    intro first second
    calc
      first = raw.moleculeComponentOfEdge first.out := (Quotient.out_eq first).symm
      _ = HardSphere.definition57ExactComponentOfLine M root := edgeOwner _
      _ = raw.moleculeComponentOfEdge second.out := (edgeOwner _).symm
      _ = second := Quotient.out_eq second⟩
  let correspondence := raw.deletedClusterGraphComponentEquivMoleculeComponent
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts
  letI : Unique graph.Component :=
    { default := graph.componentOf (raw.deletedClusterOfEdge
        (M.wellFormed.lineEndWellFormed.bottomEndOf root).1)
      uniq := fun component => correspondence.injective (Subsingleton.elim _ _) }
  have componentCount : Fintype.card graph.Component = 1 := Fintype.card_unique
  have clusterCount := Fintype.card_congr (raw.alexanderCComponentEquivDeletedCluster
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts)
  have cRank := (raw.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts).circuitRank_nonneg
  simp only [FiniteUndirectedMultigraph.circuitRank, clusterCount, Identity.card] at cRank
  have count := section14_tree_particle_count M root connected rhoZero
  have partition := atom_kind_partition raw
  have rankBound : graph.circuitRank ≤ 0 := by
    change (Fintype.card raw.OAtom : ℤ) - Fintype.card raw.DeletedCluster +
      Fintype.card graph.Component ≤ 0
    rw [componentCount]
    change raw.lineCount = raw.atomCount + 1 at count
    omega
  exact graph.circuitRank_eq_zero_iff_isForest.mp
    (le_antisymm rankBound graph.circuitRank_nonneg)

/-- The actual auxiliary forest clause in exact Definition 3.20 follows
for a single-layer tree, using the existing canonical source bridge. -/
theorem section14_single_layer_tree_exact_auxiliary_forest (M : LabeledMolecule)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (root : M.data.incidence.Line)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0) :
    M.data.ExactLayerClusterGraphIsForest M.wellFormed M.data.layers.bounds.top := by
  apply (HardSphere.definition57320ClusterGraphForest_iff
    (show HardSphere.Definition57IsSingleLayerAt M.data.layers.bounds.ellHi M from
      ⟨singleLayer, rfl⟩)).mp
  exact section14_tree_deleted_cluster_forest M root connected rhoZero

end

end Boltzmann.Molecule
