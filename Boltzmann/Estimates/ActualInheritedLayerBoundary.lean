module

public import Boltzmann.Estimates.ActualLayerBoundaryCopyCount

/-!
# Actual inherited incident ends across temporal layers

Locked arXiv:2408.07818v3, printed94, Proposition9.8 proof part4, case1.
On either side, the actual INCIDENT nonbond layer-end copies are in
bijection with the SAME original incident ends. The original atom at an
end determines its unique layer, and the retained naming preserves its
literal edge identity and original free/fixed status.

Synthetic empty-line copies have no incidence and are excluded from this
charge. Original isolated empty lines remain in the molecule and its layer
constructions, but they have no incident end in this carrier and therefore
do not contribute an atom-count prefactor. Bonds are explicitly excluded
from inherited copies; their two-sided count is a separate theorem.

The resulting reindexing is exact for arbitrary real weights, with no
assumed multiplicity, conservation, source identity, positivity, or forest
condition. The original filtered end sets are the carriers used by the
existing incident-end cardinal and energy estimates.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualInheritedLayerBoundary

open Classical
open scoped BigOperators

noncomputable section

/-- A retained nonbond side-end is precisely the original side-end with
its actual side atom in the selected layer. No bond is called inherited. -/
theorem retained_nonbond_end_iff
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side)
    (edge : data.LayerIncidentEdge layer) :
    ((data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 ≠ .bond) ↔
    data.incidence.IsEndOnSide side edge.1 ∧
      ∃ atom : data.incidence.Atom, data.layers.atomLayer atom = layer ∧
        data.incidence.EdgeAtAtomOnSide atom side edge.1 := by
  let raw := (data.layerCutMoleculeData h layer).incidence
  have form (notBond : data.incidence.edgeForm edge.1 ≠ .bond) :
      raw.edgeForm (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) =
        data.incidence.edgeForm edge.1 := by
    change (data.layerCutRawIncidence h layer
      (data.layerCutInitialLinkCount layer)).edgeForm _ = _
    rw [MoleculeData.layerCutRawIncidence_edgeForm_naming,
      MoleculeData.layerCutEdgeForm_inl, data.layerIncidentEdgeForm_inherited layer edge notBond]
  constructor
  · rintro ⟨atEnd, notBond⟩
    obtain ⟨endMember, empty | ⟨rawPort, member, portSide⟩⟩ :=
      (raw.isEndOnSide_iff side _).mp atEnd
    · have notEmpty := data.layerIncidentEdgeForm_ne_emptyEnd h layer edge
      change (data.layerCutRawIncidence h layer
        (data.layerCutInitialLinkCount layer)).edgeForm _ = .emptyEnd at empty
      exact False.elim (notEmpty (by
        simpa only [MoleculeData.layerCutRawIncidence_edgeForm_naming,
          MoleculeData.layerCutEdgeForm_inl] using empty))
    · obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective rawPort
      have namedEdge : data.layerCutEdgeEquivIdentity layer (data.layerPortCutEdge layer port) =
          data.layerCutEdgeEquivIdentity layer (Sum.inl edge) := by
        have copied := (raw.mem_portsOfEdge _ _).mp member
        change (data.layerCutRawIncidence h layer
          (data.layerCutInitialLinkCount layer)).portEdge _ = _ at copied
        rw [MoleculeData.layerCutRawIncidence_portEdge_naming] at copied
        exact copied
      have originalEdge : data.incidence.portEdge port.1 = edge.1 :=
        (data.layerPortCutEdge_eq_inl_iff layer port edge).mp
          ((data.layerCutEdgeEquivIdentity layer).injective namedEdge)
      have originalSide : data.incidence.portSide port.1 = side := by
        change (data.layerCutRawIncidence h layer
          (data.layerCutInitialLinkCount layer)).portSide _ = side at portSide
        simpa only [MoleculeData.layerCutRawIncidence_portSide_naming] using portSide
      have originalEnd : edge.1 ∈ data.incidence.endEdges := by
        apply (data.incidence.mem_endEdges _).mpr
        have forms := (raw.mem_endEdges _).mp endMember
        rw [form notBond] at forms
        exact forms
      refine ⟨(data.incidence.isEndOnSide_iff side _).mpr
        ⟨originalEnd, Or.inr ⟨port.1,
          (data.incidence.mem_portsOfEdge _ _).mpr originalEdge, originalSide⟩⟩,
        data.incidence.portAtom port.1, port.2, ?_⟩
      exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨port.1, rfl, originalSide, originalEdge⟩
  · rintro ⟨originalEnd, atom, atLayer, incident⟩
    have endMember := ((data.incidence.isEndOnSide_iff side _).mp originalEnd).1
    have notBond : data.incidence.edgeForm edge.1 ≠ .bond := by
      intro bond
      have forms := (data.incidence.mem_endEdges _).mp endMember
      rw [bond] at forms
      rcases forms with impossible | impossible | impossible <;> cases impossible
    have targetEnd : data.layerCutEdgeEquivIdentity layer (Sum.inl edge) ∈ raw.endEdges := by
      apply (raw.mem_endEdges _).mpr
      rw [form notBond]
      exact (data.incidence.mem_endEdges _).mp endMember
    let retainedAtom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
      ⟨atom, (data.layers.mem_atomsAt layer atom).mpr atLayer⟩
    have targetIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff h layer
      (data.layerCutInitialLinkCount layer) retainedAtom side edge).mpr incident
    obtain ⟨port, _atAtom, atSide, atEdge⟩ :=
      (raw.edgeAtAtomOnSide_iff _ _ _).mp targetIncident
    exact ⟨(raw.isEndOnSide_iff side _).mpr
      ⟨targetEnd, Or.inr ⟨port, (raw.mem_portsOfEdge _ _).mpr atEdge, atSide⟩⟩, notBond⟩

/-- Original side ends with an actual atom incidence; isolated empty ends
are retained elsewhere but are not members of this charged carrier. -/
abbrev OriginalIncidentEnd (data : MoleculeData) (side : Side) :=
  {edge : data.incidence.Edge // data.incidence.IsEndOnSide side edge ∧
    ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom side edge}

/-- Actual retained nonbond side-end copies, over all original atom layers. -/
abbrev InheritedIncidentEndCopy (data : MoleculeData) (h : data.WellFormed) (side : Side) :=
  Σ layer : AtomLayer data.layers.bounds, {edge : data.LayerIncidentEdge layer //
    (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 ≠ .bond}

private def copyOriginal (data : MoleculeData) (h : data.WellFormed)
    (side : Side) (copy : InheritedIncidentEndCopy data h side) : OriginalIncidentEnd data side :=
  ⟨copy.2.1.1, by
    obtain ⟨originalEnd, atom, _atLayer, incident⟩ :=
      (retained_nonbond_end_iff data h copy.1 side copy.2.1).mp copy.2.2
    exact ⟨originalEnd, atom, incident⟩⟩

private theorem copyOriginal_bijective (data : MoleculeData) (h : data.WellFormed)
    (side : Side) : Function.Bijective (copyOriginal data h side) := by
  constructor
  · rintro ⟨firstLayer, first, firstEnd⟩ ⟨secondLayer, second, secondEnd⟩ equal
    have originalEqual : first.1 = second.1 := congrArg Subtype.val equal
    obtain ⟨_firstOriginal, firstAtom, firstOwner, firstAt⟩ :=
      (retained_nonbond_end_iff data h firstLayer side first).mp firstEnd
    obtain ⟨_secondOriginal, secondAtom, secondOwner, secondAt⟩ :=
      (retained_nonbond_end_iff data h secondLayer side second).mp secondEnd
    have atomEqual : firstAtom = secondAtom :=
      h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide firstAt (originalEqual.symm ▸ secondAt)
    have layerEqual : firstLayer = secondLayer :=
      firstOwner.symm.trans ((congrArg data.layers.atomLayer atomEqual).trans secondOwner)
    cases layerEqual
    have retainedEqual : first = second := Subtype.ext originalEqual
    cases retainedEqual
    rfl
  · intro original
    obtain ⟨atom, incident⟩ := original.2.2
    obtain ⟨port, atAtom, _atSide, atEdge⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    let edge : data.LayerIncidentEdge (data.layers.atomLayer atom) :=
      ⟨original.1, port, atEdge, by
        rw [atAtom]
        exact (data.layers.mem_atomsAt _ atom).mpr rfl⟩
    have copied := (retained_nonbond_end_iff data h (data.layers.atomLayer atom) side edge).mpr
      ⟨original.2.1, atom, rfl, incident⟩
    exact ⟨⟨data.layers.atomLayer atom, edge, copied⟩, Subtype.ext rfl⟩

/-- Every original incident side-end appears in exactly one actual layer,
and decoding preserves its literal original edge identity. -/
def inheritedIncidentEndCopyEquiv (data : MoleculeData) (h : data.WellFormed) (side : Side) :
    InheritedIncidentEndCopy data h side ≃ OriginalIncidentEnd data side :=
  Equiv.ofBijective (copyOriginal data h side) (copyOriginal_bijective data h side)

/-- A synthetic empty-line edge has no incidence and cannot be charged
as an inherited incident end on either side. -/
theorem synthetic_not_incident (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (side : Side) (line : data.LayerEmptyEdge layer) :
    ¬ ∃ atom, (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side
      (data.layerCutEdgeEquivIdentity layer (Sum.inr line)) := by
  rintro ⟨atom, incident⟩
  obtain ⟨edge, same⟩ := ActualLayerBoundaryCopyCount.incident_edge_has_retained_name
    data h layer _ ⟨atom, side, incident⟩
  have impossible := (data.layerCutEdgeEquivIdentity layer).injective same
  cases impossible

/-- Exact original-end reindexing for arbitrary real weights. The filtered
original carrier is the one used by incident-end cardinality estimates. -/
theorem sum_inherited_incident_end_copies (data : MoleculeData) (h : data.WellFormed)
    (side : Side) (weight : data.incidence.Edge → ℝ) :
    (∑ copy : InheritedIncidentEndCopy data h side, weight copy.2.1.1) =
      ∑ edge ∈ (data.incidence.endEdgesOnSide side).filter (fun edge =>
        ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom side edge),
          weight edge := by
  calc
    _ = ∑ edge : OriginalIncidentEnd data side, weight edge.1 :=
      Fintype.sum_equiv (inheritedIncidentEndCopyEquiv data h side) _ _ (fun _ => rfl)
    _ = _ := (Finset.sum_subtype
      (p := fun edge => data.incidence.IsEndOnSide side edge ∧
        ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom side edge)
      ((data.incidence.endEdgesOnSide side).filter (fun edge =>
        ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom side edge))
      (fun edge => by simp only [Finset.mem_filter, RawIncidence.IsEndOnSide]) weight).symm

/-- Both inherited incident sides are charged once each, without any
synthetic or original isolated-empty-line term. -/
theorem sum_both_inherited_incident_end_copies (data : MoleculeData) (h : data.WellFormed)
    (weight : data.incidence.Edge → ℝ) :
    (∑ copy : InheritedIncidentEndCopy data h .bottom, weight copy.2.1.1) +
        (∑ copy : InheritedIncidentEndCopy data h .top, weight copy.2.1.1) =
      (∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
        ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          weight edge) +
      (∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
        ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
          weight edge) := by
  exact congrArg₂ (fun first second : ℝ => first + second)
    (sum_inherited_incident_end_copies data h .bottom weight)
    (sum_inherited_incident_end_copies data h .top weight)

end

end Boltzmann.Molecule.ActualInheritedLayerBoundary
