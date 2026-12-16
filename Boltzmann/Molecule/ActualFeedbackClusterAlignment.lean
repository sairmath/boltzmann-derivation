module

public import Boltzmann.Molecule.ActualCOnlyForestDeletion
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Actual single-layer feedback selection and raw deleted-cluster budgets

Locked arXiv:2408.07818v3, printed93--94, Proposition9.8 part3.
The exact Definition3.20 layer cluster and the edge-owned DeletedCluster
give the same equality relation on the original C-atoms when ALL original
atoms lie in the displayed layer. This is the precise alignment needed
to sum the selected-atom energy estimate over its raw cluster fibers.

The existing actual per-exact-cluster feedback selections are united on
the original atom carrier. Every raw deleted-cluster fiber of this union
is contained in one of those selections, so its cardinality is at most
rho. The same union leaves each literal exact C-skeleton a forest.
O-atoms are never selected, and neither edges nor empty lines are removed
from any carrier by this statement.

No equivalence of ALL raw clusters with ALL occurring-layer clusters is
asserted: atom-free lines need not occur at this layer under the stated
single-atom-layer hypothesis. Existing LayerCutExactQuotients and
LayerCutClusterRecollision already transport the exact layer structures
to the actual temporal cut; this file does not replace those transports.
Original-cycle reflection and the resulting original NoBondCycle result
remain separate from this cluster-budget assembly.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFeedbackClusterAlignment

open Classical
open scoped BigOperators

noncomputable section

private def edgeLayerOwner (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) :
    Option (data.ExactLayerCluster layer) :=
  if occurs : data.incidence.lineOfEdge edge ∈ data.layers.linesOccurringAt layer then
    some (data.exactLayerClusterOfLine layer ⟨data.incidence.lineOfEdge edge, occurs⟩)
  else none

private theorem edgeLayerOwner_of_incident_C
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (atom : data.LayerCAtom layer)
    {side : Side} {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide atom.1.1 side edge) :
    edgeLayerOwner data layer edge = some (data.exactLayerClusterOfCAtom h layer atom) := by
  have onLine := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide incident
  let line := data.exactLayerLineOfAtomOnLine h layer atom.1.1 atom.2
    (data.incidence.lineOfEdge edge) onLine
  have occurs : data.incidence.lineOfEdge edge ∈ data.layers.linesOccurringAt layer := line.2
  rw [edgeLayerOwner, dite_eq_left occurs]
  exact congrArg some (data.exactLayerClusterOfLine_eq_clusterOfCAtom h layer atom
    (data.incidence.lineOfEdge edge) onLine)

private theorem edgeLayerOwner_of_same_line
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    {first second : data.incidence.Edge}
    (same : data.incidence.lineOfEdge first = data.incidence.lineOfEdge second) :
    edgeLayerOwner data layer first = edgeLayerOwner data layer second := by
  unfold edgeLayerOwner
  simp only [same]

private theorem edgeLayerOwner_of_same_deleted_cluster
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    {first second : data.incidence.Edge}
    (same : data.incidence.SameDeletedCluster first second) :
    edgeLayerOwner data layer first = edgeLayerOwner data layer second := by
  induction same with
  | rel first second adjacent =>
      rcases adjacent with ⟨atom, firstSide, secondSide, kind, firstAt, secondAt⟩ | serial
      · let actual : data.LayerCAtom layer := ⟨⟨atom, kind⟩, singleLayer atom⟩
        exact (edgeLayerOwner_of_incident_C data h layer actual firstAt).trans
          (edgeLayerOwner_of_incident_C data h layer actual secondAt).symm
      · rcases serial with ⟨atom, _kind, forward⟩ | ⟨atom, _kind, backward⟩
        · exact edgeLayerOwner_of_same_line data layer forward.2.2
        · exact edgeLayerOwner_of_same_line data layer backward.2.2.symm
  | refl edge => rfl
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ firstIH secondIH => exact firstIH.trans secondIH

private theorem raw_owner_eq_of_exact_lines
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    {first second : data.ExactLayerLine layer}
    (same : data.ExactSameLayerCluster layer first second) :
    ∀ firstEdge secondEdge : data.incidence.Edge,
      data.incidence.lineOfEdge firstEdge = first.1 →
      data.incidence.lineOfEdge secondEdge = second.1 →
      data.incidence.deletedClusterOfEdge firstEdge =
        data.incidence.deletedClusterOfEdge secondEdge := by
  induction same with
  | rel first second adjacent =>
      intro firstEdge secondEdge firstLine secondLine
      obtain ⟨atom, _inLayer, kind, firstOn, secondOn⟩ := adjacent
      obtain ⟨firstPort, firstAtom, firstOwner⟩ := firstOn
      obtain ⟨secondPort, secondAtom, secondOwner⟩ := secondOn
      have firstAt : data.incidence.EdgeAtAtomOnSide atom
          (data.incidence.portSide firstPort) (data.incidence.portEdge firstPort) :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨firstPort, firstAtom, rfl, rfl⟩
      have secondAt : data.incidence.EdgeAtAtomOnSide atom
          (data.incidence.portSide secondPort) (data.incidence.portEdge secondPort) :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨secondPort, secondAtom, rfl, rfl⟩
      exact (data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq h.linePathWellFormed
        (firstLine.trans firstOwner.symm)).trans
        ((data.incidence.deletedClusterOfEdge_eq_of_cAtom kind firstAt secondAt).trans
          (data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq h.linePathWellFormed
            (secondOwner.trans secondLine.symm)))
  | refl line =>
      intro firstEdge secondEdge firstLine secondLine
      exact data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq h.linePathWellFormed
        (firstLine.trans secondLine.symm)
  | symm first second _ ih =>
      intro firstEdge secondEdge firstLine secondLine
      exact (ih secondEdge firstEdge secondLine firstLine).symm
  | trans first middle last _ _ firstIH secondIH =>
      intro firstEdge secondEdge firstLine secondLine
      let middleEdge := (h.linePathWellFormed.lineEnds.bottomEndOf middle.1).1
      have middleLine : data.incidence.lineOfEdge middleEdge = middle.1 :=
        h.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf middle.1
      exact (firstIH firstEdge middleEdge firstLine middleLine).trans
        (secondIH middleEdge secondEdge middleLine secondLine)

/-- On original C-atoms in the actual single layer, exact layer ownership
and raw edge-owned deleted-cluster ownership agree, using the SAME literal
incoming presentation edge. No all-cluster equivalence discards empty lines. -/
theorem exact_C_owner_eq_iff_raw_deleted_owner_eq
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (first second : data.LayerCAtom layer) :
    data.exactLayerClusterOfCAtom h layer first = data.exactLayerClusterOfCAtom h layer second ↔
      data.incidence.deletedClusterOfEdge ((presentations first.1.1).bottomEdgeAtSlot 0) =
        data.incidence.deletedClusterOfEdge ((presentations second.1.1).bottomEdgeAtSlot 0) := by
  have firstAt := (presentations first.1.1).bottomEdgeAtSlot_incidence 0
  have secondAt := (presentations second.1.1).bottomEdgeAtSlot_incidence 0
  have firstOn := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide firstAt
  have secondOn := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide secondAt
  let firstLine := data.exactLayerLineOfAtomOnLine h layer first.1.1 first.2
    (data.incidence.lineOfEdge ((presentations first.1.1).bottomEdgeAtSlot 0)) firstOn
  let secondLine := data.exactLayerLineOfAtomOnLine h layer second.1.1 second.2
    (data.incidence.lineOfEdge ((presentations second.1.1).bottomEdgeAtSlot 0)) secondOn
  have firstOwner : data.exactLayerClusterOfLine layer firstLine =
      data.exactLayerClusterOfCAtom h layer first :=
    data.exactLayerClusterOfLine_eq_clusterOfCAtom h layer first _ firstOn
  have secondOwner : data.exactLayerClusterOfLine layer secondLine =
      data.exactLayerClusterOfCAtom h layer second :=
    data.exactLayerClusterOfLine_eq_clusterOfCAtom h layer second _ secondOn
  constructor
  · intro owners
    have same := (data.exactLayerClusterOfLine_eq_iff layer firstLine secondLine).mp
      (firstOwner.trans (owners.trans secondOwner.symm))
    exact raw_owner_eq_of_exact_lines data h layer same _ _ rfl rfl
  · intro owners
    have same := edgeLayerOwner_of_same_deleted_cluster data h layer singleLayer
      ((data.incidence.deletedClusterOfEdge_eq_iff _ _).mp owners)
    rw [edgeLayerOwner_of_incident_C data h layer first firstAt,
      edgeLayerOwner_of_incident_C data h layer second secondAt] at same
    exact Option.some.inj same

/-- Unite the existing actual feedback choices and obtain precisely the
raw DeletedCluster budget used by the selected-atom energy estimate.
The same set retains every exact C-skeleton forest; no forest conclusion
for the original induced incidence is smuggled into the assumptions. -/
theorem exists_C_only_feedback_with_raw_cluster_budget
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster ≤ (rho : ℤ)) :
    ∃ removed : Finset data.incidence.Atom,
      (∀ atom ∈ removed, data.incidence.atomKind atom = .C) ∧
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber h layer cluster) ∧
      (∀ cluster : data.incidence.DeletedCluster,
        (removed.filter (fun atom => data.incidence.deletedClusterOfEdge
          ((presentations atom).bottomEdgeAtSlot 0) = cluster)).card ≤ rho) ∧
      ∀ cluster : data.ExactLayerCluster layer,
        ((data.exactLayerClusterBondMultigraph h layer cluster).vertexDeletion
          (Finset.univ.filter (fun vertex : data.ExactLayerClusterCAtom h layer cluster =>
            vertex.1.1.1 ∈ removed))).IsForest := by
  classical
  choose chosen belongs count _noO forests using
    (fun cluster : data.ExactLayerCluster layer =>
      ActualCOnlyForestDeletion.exists_C_only_cluster_forest_deletion data h layer cluster)
  let removed := (Finset.univ : Finset (data.ExactLayerCluster layer)).biUnion chosen
  have membership : ∀ atom ∈ removed, ∃ cluster : data.ExactLayerCluster layer,
      atom ∈ chosen cluster ∧ ∃ vertex : data.ExactLayerClusterCAtom h layer cluster,
        vertex.1.1.1 = atom := by
    intro atom member
    obtain ⟨cluster, _, chosenMember⟩ := Finset.mem_biUnion.mp member
    exact ⟨cluster, chosenMember, belongs cluster atom chosenMember⟩
  have cOnly : ∀ atom ∈ removed, data.incidence.atomKind atom = .C := by
    intro atom member
    obtain ⟨_, _, vertex, same⟩ := membership atom member
    rw [← same]
    exact vertex.1.1.2
  have chosenCard (cluster : data.ExactLayerCluster layer) : (chosen cluster).card ≤ rho := by
    have bound := (count cluster).trans (rankBound cluster)
    exact_mod_cast bound
  have totalCount : (removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster := by
    have cardinal : removed.card ≤ ∑ cluster : data.ExactLayerCluster layer,
        (chosen cluster).card := Finset.card_biUnion_le
    have castCardinal : (removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        ((chosen cluster).card : ℤ) := by exact_mod_cast cardinal
    exact castCardinal.trans (Finset.sum_le_sum (fun cluster _ => count cluster))
  refine ⟨removed, cOnly, totalCount, ?_, ?_⟩
  · intro rawCluster
    let fiber := removed.filter (fun atom => data.incidence.deletedClusterOfEdge
      ((presentations atom).bottomEdgeAtSlot 0) = rawCluster)
    by_cases nonempty : fiber.Nonempty
    · obtain ⟨first, firstMember⟩ := nonempty
      obtain ⟨firstRemoved, firstOwner⟩ := Finset.mem_filter.mp firstMember
      obtain ⟨cluster, _firstChosen, firstVertex, firstEqual⟩ := membership first firstRemoved
      have subset : fiber ⊆ chosen cluster := by
        intro atom member
        obtain ⟨atomRemoved, atomOwner⟩ := Finset.mem_filter.mp member
        obtain ⟨other, atomChosen, vertex, atomEqual⟩ := membership atom atomRemoved
        have rawSame : data.incidence.deletedClusterOfEdge
            ((presentations vertex.1.1.1).bottomEdgeAtSlot 0) =
            data.incidence.deletedClusterOfEdge
              ((presentations firstVertex.1.1.1).bottomEdgeAtSlot 0) := by
          rw [atomEqual, firstEqual]
          exact atomOwner.trans firstOwner.symm
        have owners := (exact_C_owner_eq_iff_raw_deleted_owner_eq
          data h layer singleLayer presentations vertex.1 firstVertex.1).mpr rawSame
        have equal : other = cluster := vertex.2.symm.trans (owners.trans firstVertex.2)
        exact equal ▸ atomChosen
      exact (Finset.card_le_card subset).trans (chosenCard cluster)
    · have empty : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      change fiber.card ≤ rho
      rw [empty, Finset.card_empty]
      exact Nat.zero_le rho
  · intro cluster
    have same : Finset.univ.filter
        (fun vertex : data.ExactLayerClusterCAtom h layer cluster => vertex.1.1.1 ∈ removed) =
        Finset.univ.filter
          (fun vertex : data.ExactLayerClusterCAtom h layer cluster => vertex.1.1.1 ∈ chosen cluster) := by
      ext vertex
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro member
        obtain ⟨other, chosenMember, witness, atomEqual⟩ := membership vertex.1.1.1 member
        have sameAtom : witness.1 = vertex.1 := Subtype.ext (Subtype.ext atomEqual)
        have owners := congrArg (data.exactLayerClusterOfCAtom h layer) sameAtom
        have equal : other = cluster := witness.2.symm.trans (owners.trans vertex.2)
        exact equal ▸ chosenMember
      · intro member
        exact Finset.mem_biUnion.mpr ⟨cluster, Finset.mem_univ _, member⟩
    rw [same]
    exact forests cluster

end

end Boltzmann.Molecule.ActualFeedbackClusterAlignment
