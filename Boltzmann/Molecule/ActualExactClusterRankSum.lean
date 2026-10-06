module

public import Boltzmann.Molecule.ActualFeedbackClusterAlignment
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exact cluster-rank addition on the original single layer

The exact Definition3.20 clusters are quotients of occurring original
lines, not just the nonempty connected components of the C-atom graph.
Consequently one cannot replace every cluster's component count by one.
Instead, split the literal layer C-skeleton vertices, bond identities and
connected components into their exact owner fibers. The component map is
proved bijective by projecting and lifting actual multigraph paths.
This proves rank additivity even for empty C-atom fibers.

When every original atom lies in the displayed layer, all original
O-serial steps lie there. The layer and global C-skeletons then have
literally equivalent vertex/bond carriers and the same two endpoint slots.
Their ranks agree. No AllODeletedCMolecule, supplied partition equality,
connectedness of an empty cluster, or raw/exact all-cluster equivalence
is assumed. Loops and parallel bond identities are preserved throughout.
Existing exactLayerClusterRecollisionNumber_of_cEmpty already supplies
the individual collision-free/empty-line zero contribution.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualExactClusterRankSum

open Classical Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

private theorem owner_eq_of_sameComponent
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {first second : data.LayerCAtom layer}
    (same : (data.layerCSkeletonMultigraph h layer).SameComponent first second) :
    data.exactLayerClusterOfCAtom h layer first =
      data.exactLayerClusterOfCAtom h layer second := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨bond, connected⟩ := adjacent
      change Sym2.mk (data.layerCSkeletonBondLowerEndpoint h layer bond)
        (data.layerCSkeletonBondUpperEndpoint h layer bond) = Sym2.mk first second at connected
      have owners := data.exactLayerClusterOfCAtom_lower_eq_upper h layer bond
      rcases Sym2.eq_iff.mp connected with equal | swapped
      · rw [equal.1, equal.2] at owners
        exact owners
      · rw [swapped.1, swapped.2] at owners
        exact owners.symm
  | refl atom => rfl
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ left right => exact left.trans right

private theorem lift_adjacent
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) {first second : data.LayerCAtom layer}
    (firstOwner : data.exactLayerClusterOfCAtom h layer first = cluster)
    (secondOwner : data.exactLayerClusterOfCAtom h layer second = cluster)
    (adjacent : (data.layerCSkeletonMultigraph h layer).Adjacent first second) :
    (data.exactLayerClusterBondMultigraph h layer cluster).Adjacent
      ⟨first, firstOwner⟩ ⟨second, secondOwner⟩ := by
  obtain ⟨bond, connected⟩ := adjacent
  change Sym2.mk (data.layerCSkeletonBondLowerEndpoint h layer bond)
    (data.layerCSkeletonBondUpperEndpoint h layer bond) = Sym2.mk first second at connected
  rcases Sym2.eq_iff.mp connected with equal | swapped
  · let owned : data.ExactLayerClusterBond h layer cluster :=
      ⟨bond, (congrArg (data.exactLayerClusterOfCAtom h layer) equal.1).trans firstOwner⟩
    refine ⟨owned, ?_⟩
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨Subtype.ext equal.1, Subtype.ext equal.2⟩
  · let owned : data.ExactLayerClusterBond h layer cluster :=
      ⟨bond, (congrArg (data.exactLayerClusterOfCAtom h layer) swapped.1).trans secondOwner⟩
    refine ⟨owned, ?_⟩
    apply Sym2.eq_iff.mpr
    exact Or.inr ⟨Subtype.ext swapped.1, Subtype.ext swapped.2⟩

private theorem lift_sameComponent
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) {first second : data.LayerCAtom layer}
    (same : (data.layerCSkeletonMultigraph h layer).SameComponent first second) :
    ∀ (firstOwner : data.exactLayerClusterOfCAtom h layer first = cluster)
      (secondOwner : data.exactLayerClusterOfCAtom h layer second = cluster),
      (data.exactLayerClusterBondMultigraph h layer cluster).SameComponent
        ⟨first, firstOwner⟩ ⟨second, secondOwner⟩ := by
  induction same with
  | rel first second adjacent =>
      intro firstOwner secondOwner
      exact Relation.EqvGen.rel _ _
        (lift_adjacent data h layer cluster firstOwner secondOwner adjacent)
  | refl atom =>
      intro firstOwner secondOwner
      exact Relation.EqvGen.refl _
  | symm first second _ ih =>
      intro secondOwner firstOwner
      exact Relation.EqvGen.symm _ _ (ih firstOwner secondOwner)
  | trans first middle last firstPath _ left right =>
      intro firstOwner lastOwner
      have middleOwner : data.exactLayerClusterOfCAtom h layer middle = cluster :=
        (owner_eq_of_sameComponent data h layer firstPath).symm.trans firstOwner
      exact Relation.EqvGen.trans _ _ _
        (left firstOwner middleOwner) (right middleOwner lastOwner)

private theorem forget_sameComponent
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    {first second : data.ExactLayerClusterCAtom h layer cluster}
    (same : (data.exactLayerClusterBondMultigraph h layer cluster).SameComponent first second) :
    (data.layerCSkeletonMultigraph h layer).SameComponent first.1 second.1 := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨bond, connected⟩ := adjacent
      refine Relation.EqvGen.rel _ _ ⟨bond.1, ?_⟩
      have projected := congrArg
        (Sym2.map (Subtype.val : data.ExactLayerClusterCAtom h layer cluster → data.LayerCAtom layer))
        connected
      simpa only [FiniteUndirectedMultigraph.Connects,
        MoleculeData.exactLayerClusterBondMultigraph, MoleculeData.layerCSkeletonMultigraph,
        Sym2.map_mk] using projected
  | refl atom => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first middle last _ _ left right => exact Relation.EqvGen.trans _ _ _ left right

private def componentMap
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (Σ cluster : data.ExactLayerCluster layer,
      (data.exactLayerClusterBondMultigraph h layer cluster).Component) →
      (data.layerCSkeletonMultigraph h layer).Component :=
  fun part => (data.layerCSkeletonMultigraph h layer).componentOf (Quotient.out part.2).1

private theorem componentMap_bijective
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Bijective (componentMap data h layer) := by
  let graph := data.layerCSkeletonMultigraph h layer
  have represented (cluster : data.ExactLayerCluster layer)
      (vertex : data.ExactLayerClusterCAtom h layer cluster) :
      componentMap data h layer
        ⟨cluster, (data.exactLayerClusterBondMultigraph h layer cluster).componentOf vertex⟩ =
          graph.componentOf vertex.1 := by
    apply (graph.componentOf_eq_iff _ _).mpr
    exact forget_sameComponent data h layer cluster
      (((data.exactLayerClusterBondMultigraph h layer cluster).componentOf_eq_iff
        (Quotient.out ((data.exactLayerClusterBondMultigraph h layer cluster).componentOf vertex))
        vertex).mp (Quotient.out_eq _))
  constructor
  · rintro ⟨firstCluster, first⟩ ⟨secondCluster, second⟩ equal
    change graph.componentOf (Quotient.out first).1 =
      graph.componentOf (Quotient.out second).1 at equal
    have same := (graph.componentOf_eq_iff _ _).mp equal
    have clusterEqual : firstCluster = secondCluster :=
      (Quotient.out first).2.symm.trans
        ((owner_eq_of_sameComponent data h layer same).trans (Quotient.out second).2)
    subst secondCluster
    have lifted := lift_sameComponent data h layer firstCluster same
      (Quotient.out first).2 (Quotient.out second).2
    have components : first = second := by
      calc
        first = (data.exactLayerClusterBondMultigraph h layer firstCluster).componentOf
            (Quotient.out first) := (Quotient.out_eq first).symm
        _ = (data.exactLayerClusterBondMultigraph h layer firstCluster).componentOf
            (Quotient.out second) :=
          ((data.exactLayerClusterBondMultigraph h layer firstCluster).componentOf_eq_iff _ _).mpr lifted
        _ = second := Quotient.out_eq second
    cases components
    rfl
  · intro component
    let vertex := Quotient.out component
    let cluster := data.exactLayerClusterOfCAtom h layer vertex
    refine ⟨⟨cluster, (data.exactLayerClusterBondMultigraph h layer cluster).componentOf
      ⟨vertex, rfl⟩⟩, ?_⟩
    exact (represented cluster ⟨vertex, rfl⟩).trans (Quotient.out_eq component)

/-- Sum the literal owner fibers, retaining their true component counts.
This identity holds on every physical layer, including every C-empty fiber. -/
theorem sum_exact_cluster_rank_eq_layer_skeleton_rank
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster) =
      (data.layerCSkeletonMultigraph h layer).circuitRank := by
  have vertices : (∑ cluster : data.ExactLayerCluster layer,
      Fintype.card (data.ExactLayerClusterCAtom h layer cluster)) =
        Fintype.card (data.LayerCAtom layer) := by
    simpa only [Fintype.card_sigma] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (data.exactLayerClusterOfCAtom h layer))
  have edges : (∑ cluster : data.ExactLayerCluster layer,
      Fintype.card (data.ExactLayerClusterBond h layer cluster)) =
        Fintype.card (data.LayerCSkeletonBond h layer) := by
    simpa only [Fintype.card_sigma] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun bond : data.LayerCSkeletonBond h layer =>
        data.exactLayerClusterOfCAtom h layer (data.layerCSkeletonBondLowerEndpoint h layer bond)))
  have components : (∑ cluster : data.ExactLayerCluster layer,
      Fintype.card (data.exactLayerClusterBondMultigraph h layer cluster).Component) =
        Fintype.card (data.layerCSkeletonMultigraph h layer).Component := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr
      (Equiv.ofBijective (componentMap data h layer) (componentMap_bijective data h layer))
  have verticesInt : (∑ cluster : data.ExactLayerCluster layer,
      (Fintype.card (data.ExactLayerClusterCAtom h layer cluster) : ℤ)) =
        (Fintype.card (data.LayerCAtom layer) : ℤ) := by exact_mod_cast vertices
  have edgesInt : (∑ cluster : data.ExactLayerCluster layer,
      (Fintype.card (data.ExactLayerClusterBond h layer cluster) : ℤ)) =
        (Fintype.card (data.LayerCSkeletonBond h layer) : ℤ) := by exact_mod_cast edges
  have componentsInt : (∑ cluster : data.ExactLayerCluster layer,
      (Fintype.card (data.exactLayerClusterBondMultigraph h layer cluster).Component : ℤ)) =
        (Fintype.card (data.layerCSkeletonMultigraph h layer).Component : ℤ) := by
    exact_mod_cast components
  simp only [MoleculeData.exactLayerClusterRecollisionNumber,
    FiniteUndirectedMultigraph.circuitRank, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [edgesInt, verticesInt, componentsInt]

private theorem all_bonds_in_single_layer
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (bond : data.incidence.CSkeletonBond h.linePathWellFormed) :
    data.IsLayerCSkeletonBond h layer bond := by
  refine ⟨fun atom _ => singleLayer atom.1, ?_⟩
  let segment := data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1
  have layerPath {first last : data.incidence.Edge}
      (same : data.incidence.SameMaximalOvSegment first last) :
      data.SameLayerOvSegment layer first last := by
    induction same with
    | refl => exact Relation.EqvGen.refl _
    | tail _ step ih =>
        apply Relation.EqvGen.trans _ _ _ ih
        apply Relation.EqvGen.rel
        rcases step with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
        · exact ⟨atom, singleLayer atom, kind, Or.inl serial⟩
        · exact ⟨atom, singleLayer atom, kind, Or.inr serial⟩
  exact layerPath (segment.sameMaximalOvSegment_firstEdge_of_mem segment.lastEdge_mem)

private def singleLayerSkeletonIso
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer) :
    FiniteUndirectedMultigraphIso (data.layerCSkeletonMultigraph h layer)
      (data.incidence.cSkeletonBondMultigraph h.linePathWellFormed) where
  vertexEquiv := {
    toFun := Subtype.val
    invFun := fun atom => ⟨atom, singleLayer atom.1⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }
  edgeEquiv := {
    toFun := Subtype.val
    invFun := fun bond => ⟨bond, all_bonds_in_single_layer data h layer singleLayer bond⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }
  endpoints_map := by
    intro bond
    change Sym2.mk (data.incidence.cSkeletonBondLowerCAtom h.linePathWellFormed bond.1)
        (data.incidence.cSkeletonBondUpperCAtom h.linePathWellFormed bond.1) =
      Sym2.map Subtype.val (Sym2.mk (data.layerCSkeletonBondLowerEndpoint h layer bond)
        (data.layerCSkeletonBondUpperEndpoint h layer bond))
    rw [Sym2.map_mk]
    have lower := data.incidence.eq_cSkeletonBondLowerCAtom_of_mem h.linePathWellFormed bond.1
      (data.layerCSkeletonBondLowerCAtom h layer bond) (data.layerCSkeletonBondLowerCAtom_mem h layer bond)
    have upper := data.incidence.eq_cSkeletonBondUpperCAtom_of_mem h.linePathWellFormed bond.1
      (data.layerCSkeletonBondUpperCAtom h layer bond) (data.layerCSkeletonBondUpperCAtom_mem h layer bond)
    exact congrArg₂ Sym2.mk lower.symm upper.symm

/-- On the literal single original atom layer, the complete exact cluster
rank sum is the original global C-skeleton circuit rank. Zero C-atom
clusters remain in the sum and require no invented nonempty component. -/
theorem sum_exact_cluster_rank_eq_original_skeleton_rank
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer) :
    (∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster) =
      (data.incidence.cSkeletonBondMultigraph h.linePathWellFormed).circuitRank :=
  (sum_exact_cluster_rank_eq_layer_skeleton_rank data h layer).trans
    (singleLayerSkeletonIso data h layer singleLayer).circuitRank_eq

end

end Boltzmann.Molecule.ActualExactClusterRankSum
