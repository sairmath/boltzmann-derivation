module

public import Boltzmann.Estimates.ActualLayerCutEnergyFrontier

/-!
# Exact two-sided copies of original cross-layer bonds

Locked arXiv:2408.07818v3, printed93--94, Proposition9.8 proof part4.
An ordinary temporal layer cut keeps BOTH endpoint copies of an original
cross-layer bond: a bottom end in the higher parent layer and a top end in
the lower child layer. Each side's actual incident bond-end copies, indexed
by the finite original AtomLayer carrier, are in bijection with the same
original cross-layer bonds. Thus their combined weighted sum is EXACTLY
twice the original bond sum. The weights can be arbitrary real numbers.

The retained naming is not a restriction excluding an incident edge:
every actual incident layer edge has such a name. Synthetic empty-line
edges have no incidences and are not charged. Original inherited nonbond
ends are a separate case; no assertion directs all top ends toward lower
layers. The factor two is universal and can be absorbed in the paper's C.

No energy, source, multiplicity, or boundary-volume identity is assumed.
Original edge identities, parallel bonds, layers and empty lines are kept.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerBoundaryCopyCount

open Classical
open scoped BigOperators

noncomputable section

/-- Every genuinely incident actual layer edge has a retained original
name; the synthetic empty-line branch is never an incident charge. -/
theorem incident_edge_has_retained_name
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (named : (data.layerCutMoleculeData h layer).incidence.Edge)
    (incident : ∃ atom side,
      (data.layerCutMoleculeData h layer).incidence.EdgeAtAtomOnSide atom side named) :
    ∃ edge : data.LayerIncidentEdge layer,
      named = data.layerCutEdgeEquivIdentity layer (Sum.inl edge) := by
  obtain ⟨atom, side, atEdge⟩ := incident
  obtain ⟨rawPort, _atAtom, _atSide, portEdge⟩ :=
    ((data.layerCutMoleculeData h layer).incidence.edgeAtAtomOnSide_iff _ _ _).mp atEdge
  obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective rawPort
  change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge
    (data.layerCutPortEquivIdentity layer port) = named at portEdge
  rw [MoleculeData.layerCutRawIncidence_portEdge_naming] at portEdge
  exact ⟨⟨data.incidence.portEdge port.1, port.1, rfl,
    (data.layers.mem_atomsAt layer _).mpr port.2⟩, portEdge.symm⟩

/-- The lower CHILD layer carries the top copy of an original crossing
bond. This is the opposite endpoint from the proved higher-layer bottom copy. -/
theorem retained_top_bond_iff (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    ((data.layerCutMoleculeData h layer).incidence.IsTopEnd
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 = .bond) ↔
    ∃ parent child : data.incidence.Atom,
      data.incidence.ParentVia edge.1 parent child ∧
        data.layers.atomLayer child = layer ∧ layer.1 < (data.layers.atomLayer parent).1 := by
  let raw := (data.layerCutMoleculeData h layer).incidence
  constructor
  · rintro ⟨top, bond⟩
    obtain ⟨endMember, empty | ⟨rawPort, member, side⟩⟩ := (raw.isTopEnd_iff _).mp top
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
      have originalSide : data.incidence.portSide port.1 = .top := by
        change (data.layerCutRawIncidence h layer
          (data.layerCutInitialLinkCount layer)).portSide _ = .top at side
        simpa only [MoleculeData.layerCutRawIncidence_portSide_naming] using side
      let parent := h.bondOrientation.parentAtom ⟨edge.1, bond⟩
      let child := data.incidence.portAtom port.1
      have childLayer : data.layers.atomLayer child = layer := port.2
      have childIncidence : data.incidence.EdgeAtAtomOnSide child .top edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port.1, rfl, originalSide, originalEdge⟩
      have canonical := h.bondOrientation.parentVia_endpoints ⟨edge.1, bond⟩
      have via : data.incidence.ParentVia edge.1 parent child :=
        ⟨bond, canonical.2.1, childIncidence⟩
      have above : layer.1 ≤ (data.layers.atomLayer parent).1 := by
        simpa only [childLayer] using h.parentLayersMonotone ⟨edge.1, via⟩
      have different : layer ≠ data.layers.atomLayer parent := by
        intro equal
        let retainedParent : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
          ⟨parent, (data.layers.mem_atomsAt layer parent).mpr equal.symm⟩
        let retainedChild : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
          ⟨child, (data.layers.mem_atomsAt layer child).mpr childLayer⟩
        have internal := data.bondInternalToLayer_of_parentVia h layer edge.1
          retainedParent retainedChild via
        have rawBond : raw.edgeForm (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) =
            .bond := by
          change (data.layerCutRawIncidence h layer
            (data.layerCutInitialLinkCount layer)).edgeForm _ = .bond
          rw [MoleculeData.layerCutRawIncidence_edgeForm_naming,
            MoleculeData.layerCutEdgeForm_inl]
          exact data.layerIncidentEdgeForm_internal layer edge internal
        have endForm := (raw.mem_endEdges _).mp endMember
        rw [rawBond] at endForm
        rcases endForm with impossible | impossible | impossible <;> cases impossible
      exact ⟨parent, child, via, childLayer,
        lt_of_le_of_ne above (fun equal => different (Subtype.ext equal))⟩
  · rintro ⟨parent, child, via, childLayer, parentAbove⟩
    have childMember : child ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer child).mpr childLayer
    have parentNotMember : parent ∉ data.layers.atomsAt layer := by
      intro member
      have equal := congrArg Subtype.val ((data.layers.mem_atomsAt layer parent).mp member)
      exact (ne_of_lt parentAbove) equal.symm
    obtain ⟨bottomPort, topPort, bottomAtom, _, bottomEdge, topAtom, _, topEdge⟩ :=
      data.incidence.exists_ports_of_parentVia via
    have crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1 :=
      ⟨via.1,
        ⟨topPort, (data.incidence.mem_portsOfEdge _ _).mpr topEdge,
          by simpa only [topAtom] using childMember⟩,
        ⟨bottomPort, (data.incidence.mem_portsOfEdge _ _).mpr bottomEdge,
          by simpa only [bottomAtom] using parentNotMember⟩⟩
    exact ⟨data.layerCutCrossingBond_isEndOnSide h layer
      (data.layerCutInitialLinkCount layer) edge crossing ⟨child, childMember⟩ .top via.2.2,
      via.1⟩

/-- Literal original bonds with endpoints in strictly different layers. -/
abbrev CrossLayerBond (data : MoleculeData) :=
  {edge : data.incidence.Edge // ∃ parent child : data.incidence.Atom,
    data.incidence.ParentVia edge parent child ∧
      (data.layers.atomLayer child).1 < (data.layers.atomLayer parent).1}

/-- Actual incident bond-end copies, indexed by the ORIGINAL finite layers.
The retained branch contains every incident layer edge by the theorem above. -/
abbrev IncidentBondEndCopy (data : MoleculeData) (h : data.WellFormed) (side : Side) :=
  Σ layer : AtomLayer data.layers.bounds, {edge : data.LayerIncidentEdge layer //
    (data.layerCutMoleculeData h layer).incidence.IsEndOnSide side
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 = .bond}

private theorem copy_witness (data : MoleculeData) (h : data.WellFormed)
    (side : Side) (copy : IncidentBondEndCopy data h side) :
    ∃ parent child : data.incidence.Atom,
      data.incidence.ParentVia copy.2.1.1 parent child ∧
        (data.layers.atomLayer child).1 < (data.layers.atomLayer parent).1 ∧
        data.layers.atomLayer (match side with | .bottom => parent | .top => child) = copy.1 := by
  cases side with
  | bottom =>
      obtain ⟨parent, child, via, parentLayer, below⟩ :=
        (ActualLayerCutEnergyFrontier.retained_bottom_bond_iff data h copy.1 copy.2.1).mp copy.2.2
      exact ⟨parent, child, via, by simpa only [parentLayer] using below, parentLayer⟩
  | top =>
      obtain ⟨parent, child, via, childLayer, above⟩ :=
        (retained_top_bond_iff data h copy.1 copy.2.1).mp copy.2.2
      exact ⟨parent, child, via, by simpa only [childLayer] using above, childLayer⟩

private def copyOriginal (data : MoleculeData) (h : data.WellFormed)
    (side : Side) (copy : IncidentBondEndCopy data h side) : CrossLayerBond data :=
  ⟨copy.2.1.1, by
    obtain ⟨parent, child, via, different, _⟩ := copy_witness data h side copy
    exact ⟨parent, child, via, different⟩⟩

private theorem copyOriginal_bijective (data : MoleculeData) (h : data.WellFormed)
    (side : Side) : Function.Bijective (copyOriginal data h side) := by
  constructor
  · rintro ⟨firstLayer, first, firstEnd⟩ ⟨secondLayer, second, secondEnd⟩ equal
    have originalEqual : first.1 = second.1 := congrArg Subtype.val equal
    obtain ⟨firstParent, firstChild, firstVia, _, firstOwner⟩ :=
      copy_witness data h side ⟨firstLayer, first, firstEnd⟩
    obtain ⟨secondParent, secondChild, secondVia, _, secondOwner⟩ :=
      copy_witness data h side ⟨secondLayer, second, secondEnd⟩
    have parentEqual : firstParent = secondParent :=
      h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide firstVia.2.1
        (originalEqual.symm ▸ secondVia.2.1)
    have childEqual : firstChild = secondChild :=
      h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide firstVia.2.2
        (originalEqual.symm ▸ secondVia.2.2)
    have layerEqual : firstLayer = secondLayer := by
      cases side with
      | bottom =>
          exact firstOwner.symm.trans
            ((congrArg data.layers.atomLayer parentEqual).trans secondOwner)
      | top =>
          exact firstOwner.symm.trans
            ((congrArg data.layers.atomLayer childEqual).trans secondOwner)
    cases layerEqual
    have retainedEqual : first = second := Subtype.ext originalEqual
    cases retainedEqual
    rfl
  · intro original
    obtain ⟨parent, child, via, below⟩ := original.2
    have different : data.layers.atomLayer child ≠ data.layers.atomLayer parent := by
      intro equal
      exact (ne_of_lt below) (congrArg Subtype.val equal)
    obtain ⟨lower, upper, lowerEqual, upperEqual, _lowerForm, _upperForm,
      _lowerName, _upperName⟩ :=
      data.layerCutOriginalBond_boundaryNames h original.1 parent child via different
    cases side with
    | bottom =>
        have copied :
            (data.layerCutMoleculeData h (data.layers.atomLayer parent)).incidence.IsBottomEnd
                (data.layerCutEdgeEquivIdentity (data.layers.atomLayer parent) (Sum.inl upper)) ∧
              data.incidence.edgeForm upper.1 = .bond :=
          (ActualLayerCutEnergyFrontier.retained_bottom_bond_iff data h _ upper).mpr
            ⟨parent, child, by simpa only [upperEqual] using via, rfl, below⟩
        refine ⟨⟨data.layers.atomLayer parent, upper, copied⟩, ?_⟩
        exact Subtype.ext upperEqual
    | top =>
        have copied :
            (data.layerCutMoleculeData h (data.layers.atomLayer child)).incidence.IsTopEnd
                (data.layerCutEdgeEquivIdentity (data.layers.atomLayer child) (Sum.inl lower)) ∧
              data.incidence.edgeForm lower.1 = .bond :=
          (retained_top_bond_iff data h _ lower).mpr
            ⟨parent, child, by simpa only [lowerEqual] using via, rfl, below⟩
        refine ⟨⟨data.layers.atomLayer child, lower, copied⟩, ?_⟩
        exact Subtype.ext lowerEqual

/-- EACH side has exactly one actual layer-end copy of every original
cross-layer bond. The map preserves the literal original edge identity. -/
def incidentBondEndCopyEquiv (data : MoleculeData) (h : data.WellFormed) (side : Side) :
    IncidentBondEndCopy data h side ≃ CrossLayerBond data :=
  Equiv.ofBijective (copyOriginal data h side) (copyOriginal_bijective data h side)

/-- Exact reindexing on either side; no positivity assumption is needed. -/
theorem sum_incident_bond_end_copies (data : MoleculeData) (h : data.WellFormed)
    (side : Side) (weight : data.incidence.Edge → ℝ) :
    (∑ copy : IncidentBondEndCopy data h side, weight copy.2.1.1) =
      ∑ edge : CrossLayerBond data, weight edge.1 := by
  exact Fintype.sum_equiv (incidentBondEndCopyEquiv data h side) _ _ (fun _ => rfl)

/-- Both real endpoint copies contribute, exactly once each. This is the
universal factor two in the ordinary multilayer boundary-weight sum. -/
theorem sum_both_incident_bond_end_copies (data : MoleculeData) (h : data.WellFormed)
    (weight : data.incidence.Edge → ℝ) :
    (∑ copy : IncidentBondEndCopy data h .bottom, weight copy.2.1.1) +
        (∑ copy : IncidentBondEndCopy data h .top, weight copy.2.1.1) =
      2 * ∑ edge : CrossLayerBond data, weight edge.1 := by
  rw [sum_incident_bond_end_copies, sum_incident_bond_end_copies]
  ring

end

end Boltzmann.Molecule.ActualLayerBoundaryCopyCount
