module

public import Boltzmann.Estimates.ActualInheritedLayerBoundary
public import Mathlib.Logic.Equiv.Basic

/-!
# Exact weights on all actual incident temporal-layer boundaries

Locked paper, printed94, Proposition9.8 Part4. Every actual INCIDENT side
end has a unique retained original edge name. It is either an inherited
nonbond end or a copy of an original crossing bond, never both. The explicit
per-layer equivalence below proves this disjoint decomposition on the
native cut-edge carrier, rather than assuming a boundary-sum law.

C1720 reindexes inherited copies to original incident ends exactly once.
C1715 reindexes bond copies on EACH side to the distinct original crossing
bonds. Therefore the complete bottom-plus-top layer sum equals the two
original incident-end sums plus TWICE the distinct crossing-bond sum.

Weights are arbitrary real numbers, with no positivity, velocity, energy,
forest or source-measure hypothesis. Values assigned to synthetic empty
layer edges are arbitrary and disappear because such edges have no actual
incidence. Original isolated empty edges remain in the molecule, but are
not charged as incident original ends. All original edge identities and
actual finite layer indices are retained.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerBoundaryWeightSum

open Classical ActualLayerBoundaryCopyCount ActualInheritedLayerBoundary
open scoped BigOperators

noncomputable section

/-- Transport arbitrary original real weights through the exact edge
naming; the independent synthetic-empty values are never charged below. -/
def transportedWeight
    (data : MoleculeData) (h : data.WellFormed)
    (weight : data.incidence.Edge → ℝ)
    (emptyWeight : ∀ layer : AtomLayer data.layers.bounds, data.LayerEmptyEdge layer → ℝ)
    (layer : AtomLayer data.layers.bounds)
    (named : (data.layerCutMoleculeData h layer).incidence.Edge) : ℝ :=
  match (data.layerCutEdgeEquivIdentity layer).symm named with
  | .inl edge => weight edge.1
  | .inr line => emptyWeight layer line

@[simp] theorem transportedWeight_retained
    (data : MoleculeData) (h : data.WellFormed)
    (weight : data.incidence.Edge → ℝ)
    (emptyWeight : ∀ layer : AtomLayer data.layers.bounds, data.LayerEmptyEdge layer → ℝ)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    transportedWeight data h weight emptyWeight layer
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) = weight edge.1 := by
  simp only [transportedWeight, Equiv.symm_apply_apply]

private theorem retained_end_incident
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side)
    (edge : data.LayerIncidentEdge layer)
    (atEnd : (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))) :
    ∃ atom : (data.layerCutMoleculeData h layer).incidence.Atom,
      (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) := by
  let raw := (data.layerCutMoleculeData h layer).incidence
  obtain ⟨_endMember, empty | ⟨port, member, atSide⟩⟩ :=
    (raw.isEndOnSide_iff side _).mp atEnd
  · have notEmpty := data.layerIncidentEdgeForm_ne_emptyEnd h layer edge
    change (data.layerCutRawIncidence h layer
      (data.layerCutInitialLinkCount layer)).edgeForm _ = .emptyEnd at empty
    exact False.elim (notEmpty (by
      simpa only [MoleculeData.layerCutRawIncidence_edgeForm_naming,
        MoleculeData.layerCutEdgeForm_inl] using empty))
  · exact ⟨raw.portAtom port, (raw.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨port, rfl, atSide, (raw.mem_portsOfEdge _ _).mp member⟩⟩

private def retainedIncidentEndEquiv
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side) :
    {edge : data.LayerIncidentEdge layer //
      (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))} ≃
    {named : (data.layerCutMoleculeData h layer).incidence.Edge //
      (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side named ∧
        ∃ atom, (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side named} :=
  Equiv.ofBijective
    (fun edge => ⟨data.layerCutEdgeEquivIdentity layer (Sum.inl edge.1), edge.2,
      retained_end_incident data h layer side edge.1 edge.2⟩) (by
    constructor
    · intro first second equal
      apply Subtype.ext
      exact Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective
        (congrArg Subtype.val equal))
    · intro named
      obtain ⟨atom, incident⟩ := named.2.2
      obtain ⟨edge, same⟩ := incident_edge_has_retained_name
        data h layer named.1 ⟨atom, side, incident⟩
      refine ⟨⟨edge, ?_⟩, Subtype.ext same.symm⟩
      exact same ▸ named.2.1)

/-- ALL native incident side ends are exactly the disjoint union of
inherited nonbond and crossing-bond retained names, in this actual layer. -/
def incidentEndSplitEquiv
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side) :
    ({edge : data.LayerIncidentEdge layer //
      (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 ≠ .bond} ⊕
    {edge : data.LayerIncidentEdge layer //
      (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 = .bond}) ≃
    {named : (data.layerCutMoleculeData h layer).incidence.Edge //
      (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side named ∧
        ∃ atom, (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side named} := by
  classical
  let atEnd := fun edge : data.LayerIncidentEdge layer =>
    (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))
  let bond := fun edge : data.LayerIncidentEdge layer => data.incidence.edgeForm edge.1 = .bond
  exact (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter atEnd bond).symm
      (Equiv.subtypeSubtypeEquivSubtypeInter atEnd (fun edge => ¬ bond edge)).symm).trans
      ((Equiv.sumCompl (fun edge : {edge // atEnd edge} => bond edge.1)).trans
        (retainedIncidentEndEquiv data h layer side)))

private theorem layer_sum_split
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side)
    (weight : data.incidence.Edge → ℝ)
    (emptyWeight : ∀ layer : AtomLayer data.layers.bounds, data.LayerEmptyEdge layer → ℝ) :
    (∑ named ∈ ((data.layerCutMoleculeData h layer).incidence.endEdgesOnSide side).filter
      (fun named => ∃ atom,
        (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side named),
        transportedWeight data h weight emptyWeight layer named) =
      (∑ edge : {edge : data.LayerIncidentEdge layer //
        (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
          (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
        data.incidence.edgeForm edge.1 ≠ .bond}, weight edge.1.1) +
      ∑ edge : {edge : data.LayerIncidentEdge layer //
        (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
          (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
        data.incidence.edgeForm edge.1 = .bond}, weight edge.1.1 := by
  classical
  let raw := (data.layerCutMoleculeData h layer).incidence
  let inherited := {edge : data.LayerIncidentEdge layer //
    raw.IsEndOnSide side (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 ≠ .bond}
  let crossing := {edge : data.LayerIncidentEdge layer //
    raw.IsEndOnSide side (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 = .bond}
  let native := {named : raw.Edge // raw.IsEndOnSide side named ∧
    ∃ atom, raw.EdgeAtAtomOnSide atom side named}
  let splitWeight : inherited ⊕ crossing → ℝ :=
    Sum.elim (fun edge => weight edge.1.1) (fun edge => weight edge.1.1)
  have reindex : (∑ copy : inherited ⊕ crossing, splitWeight copy) =
      ∑ named : native, transportedWeight data h weight emptyWeight layer named.1 := by
    apply Fintype.sum_equiv (incidentEndSplitEquiv data h layer side)
    intro copy
    cases copy with
    | inl edge =>
        change weight edge.1.1 = transportedWeight data h weight emptyWeight layer
          (data.layerCutEdgeEquivIdentity layer (Sum.inl edge.1))
        exact (transportedWeight_retained data h weight emptyWeight layer edge.1).symm
    | inr edge =>
        change weight edge.1.1 = transportedWeight data h weight emptyWeight layer
          (data.layerCutEdgeEquivIdentity layer (Sum.inl edge.1))
        exact (transportedWeight_retained data h weight emptyWeight layer edge.1).symm
  calc
    _ = ∑ named : native, transportedWeight data h weight emptyWeight layer named.1 :=
      Finset.sum_subtype
        (p := fun named => raw.IsEndOnSide side named ∧
          ∃ atom, raw.EdgeAtAtomOnSide atom side named)
        ((raw.endEdgesOnSide side).filter (fun named => ∃ atom, raw.EdgeAtAtomOnSide atom side named))
        (fun named => by simp only [Finset.mem_filter, RawIncidence.IsEndOnSide])
        (transportedWeight data h weight emptyWeight layer)
    _ = ∑ copy : inherited ⊕ crossing, splitWeight copy := reindex.symm
    _ = _ := Fintype.sum_sum_type splitWeight

/-- On either side the complete actual incident layer sum is the inherited
original incident-end sum plus ONE distinct original crossing-bond sum. -/
theorem sum_layer_incident_end_weights
    (data : MoleculeData) (h : data.WellFormed) (side : Side)
    (weight : data.incidence.Edge → ℝ)
    (emptyWeight : ∀ layer : AtomLayer data.layers.bounds, data.LayerEmptyEdge layer → ℝ) :
    (∑ layer : AtomLayer data.layers.bounds,
      ∑ named ∈ ((data.layerCutMoleculeData h layer).incidence.endEdgesOnSide side).filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side named),
          transportedWeight data h weight emptyWeight layer named) =
      (∑ edge ∈ (data.incidence.endEdgesOnSide side).filter
        (fun edge => ∃ atom, data.incidence.EdgeAtAtomOnSide atom side edge), weight edge) +
        ∑ edge : CrossLayerBond data, weight edge.1 := by
  classical
  calc
    _ = (∑ copy : InheritedIncidentEndCopy data h side, weight copy.2.1.1) +
        ∑ copy : IncidentBondEndCopy data h side, weight copy.2.1.1 := by
      simp only [Fintype.sum_sigma]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro layer _
      exact layer_sum_split data h layer side weight emptyWeight
    _ = _ := by
      rw [sum_inherited_incident_end_copies, sum_incident_bond_end_copies]

/-- Exact two-sided Part4 decomposition, for arbitrary original real
weights: inherited incident ends once, distinct crossing bonds twice. -/
theorem sum_layer_bottom_top_weights
    (data : MoleculeData) (h : data.WellFormed)
    (weight : data.incidence.Edge → ℝ)
    (emptyWeight : ∀ layer : AtomLayer data.layers.bounds, data.LayerEmptyEdge layer → ℝ) :
    (∑ layer : AtomLayer data.layers.bounds,
      ((∑ named ∈ (data.layerCutMoleculeData h layer).incidence.bottomEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom .bottom named),
          transportedWeight data h weight emptyWeight layer named) +
      ∑ named ∈ (data.layerCutMoleculeData h layer).incidence.topEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom .top named),
          transportedWeight data h weight emptyWeight layer named)) =
      ((∑ edge ∈ data.incidence.bottomEndEdges.filter
        (fun edge => ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge), weight edge) +
      ∑ edge ∈ data.incidence.topEndEdges.filter
        (fun edge => ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge), weight edge) +
        2 * ∑ edge : CrossLayerBond data, weight edge.1 := by
  classical
  rw [Finset.sum_add_distrib]
  have bottom := sum_layer_incident_end_weights data h .bottom weight emptyWeight
  have top := sum_layer_incident_end_weights data h .top weight emptyWeight
  change (∑ layer : AtomLayer data.layers.bounds,
      ∑ named ∈ (data.layerCutMoleculeData h layer).incidence.bottomEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom .bottom named),
          transportedWeight data h weight emptyWeight layer named) = _ at bottom
  change (∑ layer : AtomLayer data.layers.bounds,
      ∑ named ∈ (data.layerCutMoleculeData h layer).incidence.topEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom .top named),
          transportedWeight data h weight emptyWeight layer named) = _ at top
  rw [bottom, top]
  simp only [RawIncidence.bottomEndEdges, RawIncidence.topEndEdges]
  ring

end

end Boltzmann.Molecule.ActualLayerBoundaryWeightSum
