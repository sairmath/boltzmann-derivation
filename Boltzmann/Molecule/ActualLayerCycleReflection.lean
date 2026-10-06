module

public import Boltzmann.Molecule.Section10.ExactCycleSkeletonBlocks
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Original layer cycles meet a C-skeleton forest deletion

Paper page 93, proof of Proposition 9.8, Part 3.  The auxiliary-cluster
forest is the actual single-layer condition of Definition 3.20.  After
deleting original atom identities, suppose each actual cluster C-skeleton
is a forest.  Then no genuine original layer bond cycle avoids the deletion.

The proof retains the original cycle and its maximal O-serial segment
identities.  A maximum-rank surviving C-vertex would have two different
incident original cycle edges.  Their compressed bonds must have the same
child in the skeleton forest, which is impossible.  This argument retains
parallel bonds and does not confuse the auxiliary O graph with the cluster
C-skeleton.  It requires neither deletion of an O-atom nor disappearance of
isolated empty ends.

The endpoint is the literal `ExactLayerBondCycle` obstruction.  Conversion
from an induced raw graph's `NoBondCycle` predicate to this cycle witness is
not asserted here; one-bond loops are separately excluded by original parent
acyclicity in `exactLayerBondCycle_singleton_impossible`.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerCycleReflection

open Boltzmann.Combinatorics
open FiniteUndirectedMultigraph

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem cycle_rooted_presentation {α : Type*} (cycle : Cycle α)
    (entry : α) (member : entry ∈ cycle) :
    ∃ rest : List α, cycle = (entry :: rest : List α) := by
  induction cycle using Quotient.inductionOn' with | _ entries =>
    obtain ⟨first, last, equal⟩ := List.mem_iff_append.mp (show entry ∈ entries from member)
    subst entries
    refine ⟨last ++ first, Quotient.sound ?_⟩
    exact ⟨first.length, by
      simpa only [List.cons_append] using List.rotate_append_length_eq first (entry :: last)⟩

private theorem two_original_incident_edges
    (data : MoleculeData) {layer : AtomLayer data.layers.bounds}
    (cycle : data.ExactLayerBondCycle layer) {atom : data.incidence.Atom}
    (member : atom ∈ cycle.atomSet data) :
    ∃ first ∈ cycle.edgeSet data, ∃ second ∈ cycle.edgeSet data,
      first ≠ second ∧
      (∃ side, data.incidence.EdgeAtAtomOnSide atom side first) ∧
      (∃ side, data.incidence.EdgeAtAtomOnSide atom side second) := by
  classical
  obtain ⟨entry, included, rfl⟩ := (cycle.mem_atomSet data atom).mp member
  obtain ⟨rest, representation⟩ := cycle_rooted_presentation cycle.entries entry included
  have length := cycle.two_le
  rw [representation, Cycle.length_coe, List.length_cons] at length
  have nonempty : rest ≠ [] := by intro empty; simp [empty] at length
  have chain := cycle.connected
  rw [representation, Cycle.chain_coe_cons] at chain
  have closing := chain.tail.rel_getLast_head_of_append nonempty (List.cons_ne_nil entry [])
  have lastMember : rest.getLast nonempty ∈ cycle.entries := by
    rw [representation]
    exact List.mem_cons_of_mem _ (List.getLast_mem nonempty)
  have distinct : entry.2.1 ≠ (rest.getLast nonempty).2.1 := by
    intro equal
    have nodup : (entry.2 :: rest.map Prod.snd).Nodup := by
      simpa only [representation, Cycle.map_coe, List.map_cons, Cycle.nodup_coe_iff]
        using cycle.bondNodup
    exact (List.nodup_cons.mp nodup).1
      ((Subtype.ext equal : entry.2 = (rest.getLast nonempty).2).symm ▸
        List.mem_map_of_mem (List.getLast_mem nonempty))
  refine ⟨entry.2.1, (cycle.mem_edgeSet data _).mpr ⟨entry, included, rfl⟩,
    (rest.getLast nonempty).2.1,
    (cycle.mem_edgeSet data _).mpr ⟨_, lastMember, rfl⟩, distinct, ?_, ?_⟩
  · cases rest with
    | nil => exact False.elim (nonempty rfl)
    | cons next tail =>
        rcases chain.rel with forward | backward
        · exact ⟨.bottom, forward.2.1⟩
        · exact ⟨.top, backward.2.2⟩
  · rcases closing with forward | backward
    · exact ⟨.top, forward.2.2⟩
    · exact ⟨.bottom, backward.2.1⟩

private theorem original_C_incidence_is_boundary
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (bond : data.LayerCSkeletonBond hdata layer)
    (atom : data.LayerCAtom layer) {edge : data.incidence.Edge}
    (member : edge ∈ bond.1.1.1)
    (incident : ∃ side, data.incidence.EdgeAtAtomOnSide atom.1.1 side edge) :
    (edge = (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed bond.1.1).firstEdge ∧
      data.layerCSkeletonBondLowerEndpoint hdata layer bond = atom) ∨
    (edge = (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed bond.1.1).lastEdge ∧
      data.layerCSkeletonBondUpperEndpoint hdata layer bond = atom) := by
  have listMember : edge ∈
      (data.incidence.orientedCSkeletonEdge hdata.linePathWellFormed bond.1.1).edges := by
    rw [← List.mem_toFinset, data.incidence.orientedCSkeletonEdge_toFinset]
    exact member
  obtain ⟨side, incident⟩ := incident
  cases side with
  | top =>
      obtain ⟨previous, serial⟩ := hdata.linePathWellFormed.exists_serialAt_of_top_incidence incident
      have boundary := data.incidence.eq_firstEdge_of_cAtom_below
        hdata.linePathWellFormed atom.1.2 serial listMember
      refine Or.inl ⟨boundary, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have lower := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        (data.layerCSkeletonBondLowerCAtom_mem hdata layer bond)
      rw [← boundary] at lower
      exact hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide lower incident
  | bottom =>
      obtain ⟨port, portAtom, portSide, portEdge⟩ :=
        (data.incidence.edgeAtAtomOnSide_iff atom.1.1 .bottom edge).mp incident
      obtain ⟨next, serial⟩ := hdata.linePathWellFormed.exists_serialAt_portEdge
        ((data.incidence.mem_bottomPortsAt atom.1.1 port).mpr ⟨portAtom, portSide⟩)
      rw [portEdge] at serial
      have boundary := data.incidence.eq_lastEdge_of_cAtom_above
        hdata.linePathWellFormed atom.1.2 serial listMember
      refine Or.inr ⟨boundary, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have upper := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
        (data.layerCSkeletonBondUpperCAtom_mem hdata layer bond)
      rw [← boundary] at upper
      exact hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide upper incident

/-- The genuine original layer cycle cannot survive actual clusterwise
C-skeleton forest deletion.  `removed` is a set of ORIGINAL atom identities;
the result applies in particular to the C-only sets produced by C1698. -/
theorem exactLayerBondCycle_meets_removed
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest hdata layer)
    (removed : Finset data.incidence.Atom)
    (clusterForests : ∀ cluster : data.ExactLayerCluster layer,
      ((data.exactLayerClusterBondMultigraph hdata layer cluster).vertexDeletion
        (Finset.univ.filter (fun atom : data.ExactLayerClusterCAtom hdata layer cluster =>
          atom.1.1.1 ∈ removed))).IsForest)
    (cycle : data.ExactLayerBondCycle layer) :
    ∃ atom ∈ cycle.atomSet data, atom ∈ removed := by
  classical
  by_contra meets
  have avoids (atom : data.incidence.Atom) (member : atom ∈ cycle.atomSet data) :
      atom ∉ removed := by
    intro deleted
    exact meets ⟨atom, member, deleted⟩
  obtain ⟨anchor, anchorMem, owner⟩ :=
    cycle.C_atoms_same_exactCluster data hdata auxiliaryForest
  let cluster := data.exactLayerClusterOfCAtom hdata layer anchor
  let G := data.exactLayerClusterBondMultigraph hdata layer cluster
  let deleted : Finset (data.ExactLayerClusterCAtom hdata layer cluster) :=
    Finset.univ.filter (fun atom => atom.1.1.1 ∈ removed)
  let H := G.vertexDeletion deleted
  let certificate := H.rankedForestCertificateOfForest (clusterForests cluster)
  let active : Finset (KeptVertex deleted) :=
    Finset.univ.filter (fun atom => atom.1.1.1.1 ∈ cycle.atomSet data)
  have anchorKept : (⟨anchor, rfl⟩ : data.ExactLayerClusterCAtom hdata layer cluster) ∉
      deleted := by
    simpa only [deleted, Finset.mem_filter, Finset.mem_univ, true_and] using
      avoids anchor.1.1 anchorMem
  have activeNonempty : active.Nonempty := by
    refine ⟨⟨⟨anchor, rfl⟩, anchorKept⟩, ?_⟩
    simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using anchorMem
  obtain ⟨highest, highestMem, maximal⟩ := active.exists_max_image certificate.rank activeNonempty
  have highestCycle : highest.1.1.1.1 ∈ cycle.atomSet data :=
    (Finset.mem_filter.mp highestMem).2
  have compressed (edge : data.incidence.Edge) (member : edge ∈ cycle.edgeSet data) :
      ∃ bond : G.KeptEdge deleted,
        bond.1.1.1.1 = data.incidence.maximalOvSegmentOf edge ∧
        ∃ lower upper : KeptVertex deleted,
          H.Connects bond lower upper ∧
          lower.1.1 = data.layerCSkeletonBondLowerEndpoint hdata layer bond.1.1 ∧
          upper.1.1 = data.layerCSkeletonBondUpperEndpoint hdata layer bond.1.1 ∧
          lower ∈ active ∧ upper ∈ active := by
    let segment : {segment : data.incidence.MaximalOvSegment //
        segment ∈ cycle.maximalSegments data} :=
      ⟨data.incidence.maximalOvSegmentOf edge, Finset.mem_image.mpr ⟨edge, member, rfl⟩⟩
    let original := cycle.segmentBond data hdata auxiliaryForest segment
    have ends := cycle.segmentBond_endpoints_mem data hdata auxiliaryForest segment
    let lower : data.ExactLayerClusterCAtom hdata layer cluster :=
      ⟨data.layerCSkeletonBondLowerEndpoint hdata layer original, owner _ ends.1⟩
    let upper : data.ExactLayerClusterCAtom hdata layer cluster :=
      ⟨data.layerCSkeletonBondUpperEndpoint hdata layer original, owner _ ends.2⟩
    let bond : data.ExactLayerClusterBond hdata layer cluster := ⟨original, lower.2⟩
    have endpoints : G.endpoints bond = Sym2.mk lower upper := rfl
    have lowerKept : lower ∉ deleted := by
      simpa only [deleted, Finset.mem_filter, Finset.mem_univ, true_and] using
        avoids lower.1.1.1 ends.1
    have upperKept : upper ∉ deleted := by
      simpa only [deleted, Finset.mem_filter, Finset.mem_univ, true_and] using
        avoids upper.1.1.1 ends.2
    have kept : ∀ atom ∈ G.endpoints bond, atom ∉ deleted := by
      intro atom included
      rw [endpoints, Sym2.mem_iff] at included
      rcases included with rfl | rfl
      · exact lowerKept
      · exact upperKept
    refine ⟨⟨bond, kept⟩, ?_, ⟨lower, lowerKept⟩, ⟨upper, upperKept⟩,
      ?_, rfl, rfl, ?_, ?_⟩
    · exact cycle.segmentBond_segment data hdata auxiliaryForest segment
    · change Sym2.map (G.toKeptVertex ⟨bond, kept⟩) (G.endpoints bond) = _
      rw [endpoints, Sym2.map_mk, G.toKeptVertex_of_notMem _ lowerKept,
        G.toKeptVertex_of_notMem _ upperKept]
    · simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using ends.1
    · simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using ends.2
  have forcedChild (bond : G.KeptEdge deleted)
      (endpoints : ∀ atom ∈ H.endpoints bond, atom ∈ active)
      (incident : highest ∈ H.endpoints bond) : certificate.edgeChild bond = highest := by
    have childMem : certificate.edgeChild bond ∈ active := endpoints _ (by
      rw [certificate.connects bond]
      exact Sym2.mem_mk_right _ _)
    rw [certificate.connects bond, Sym2.mem_iff] at incident
    rcases incident with parentEqual | childEqual
    · have upper := maximal _ childMem
      have strict := certificate.rank_decreases bond
      rw [← parentEqual] at strict
      omega
    · exact childEqual.symm
  obtain ⟨first, firstMem, second, secondMem, distinct, firstInc, secondInc⟩ :=
    two_original_incident_edges data cycle highestCycle
  obtain ⟨firstBond, firstSegment, lower, upper, connects, lowerName, upperName,
    lowerMem, upperMem⟩ := compressed first firstMem
  obtain ⟨secondBond, secondSegment, lower', upper', connects', lowerName', upperName',
    lowerMem', upperMem'⟩ := compressed second secondMem
  have firstBoundary := original_C_incidence_is_boundary data hdata layer
    firstBond.1.1 highest.1.1
    (by rw [firstSegment]; exact data.incidence.mem_maximalOvSegmentOf first) firstInc
  have secondBoundary := original_C_incidence_is_boundary data hdata layer
    secondBond.1.1 highest.1.1
    (by rw [secondSegment]; exact data.incidence.mem_maximalOvSegmentOf second) secondInc
  have firstHighest : highest = lower ∨ highest = upper := by
    rcases firstBoundary with ⟨_, name⟩ | ⟨_, name⟩
    · apply Or.inl
      apply Subtype.ext
      apply Subtype.ext
      exact name.symm.trans lowerName.symm
    · apply Or.inr
      apply Subtype.ext
      apply Subtype.ext
      exact name.symm.trans upperName.symm
  have secondHighest : highest = lower' ∨ highest = upper' := by
    rcases secondBoundary with ⟨_, name⟩ | ⟨_, name⟩
    · apply Or.inl
      apply Subtype.ext
      apply Subtype.ext
      exact name.symm.trans lowerName'.symm
    · apply Or.inr
      apply Subtype.ext
      apply Subtype.ext
      exact name.symm.trans upperName'.symm
  have firstChild : certificate.edgeChild firstBond = highest :=
    forcedChild firstBond (by
      intro atom included
      rw [connects, Sym2.mem_iff] at included
      rcases included with rfl | rfl
      · exact lowerMem
      · exact upperMem) (by
        rw [connects, Sym2.mem_iff]
        exact firstHighest)
  have secondChild : certificate.edgeChild secondBond = highest :=
    forcedChild secondBond (by
      intro atom included
      rw [connects', Sym2.mem_iff] at included
      rcases included with rfl | rfl
      · exact lowerMem'
      · exact upperMem') (by
        rw [connects', Sym2.mem_iff]
        exact secondHighest)
  have sameBond : firstBond = secondBond :=
    certificate.edgeChild_injective (firstChild.trans secondChild.symm)
  have notLoop : data.layerCSkeletonBondLowerEndpoint hdata layer firstBond.1.1 ≠
      data.layerCSkeletonBondUpperEndpoint hdata layer firstBond.1.1 := by
    intro loop
    have equal : lower = upper := by
      apply Subtype.ext
      apply Subtype.ext
      exact lowerName.trans (loop.trans upperName.symm)
    have pairs := connects.order_eq_or_swap (certificate.connects firstBond)
    have strict := certificate.rank_decreases firstBond
    rcases pairs with ⟨parent, child⟩ | ⟨child, parent⟩
    · rw [← parent, ← child, equal] at strict
      exact Nat.lt_irrefl _ strict
    · rw [← parent, ← child, equal] at strict
      exact Nat.lt_irrefl _ strict
  rw [← sameBond] at secondBoundary
  rcases firstBoundary with ⟨firstEqual, firstName⟩ | ⟨firstEqual, firstName⟩ <;>
    rcases secondBoundary with ⟨secondEqual, secondName⟩ | ⟨secondEqual, secondName⟩
  · exact distinct (firstEqual.trans secondEqual.symm)
  · exact notLoop (firstName.trans secondName.symm)
  · exact notLoop (secondName.trans firstName.symm)
  · exact distinct (firstEqual.trans secondEqual.symm)

end

end Boltzmann.Molecule.ActualLayerCycleReflection
