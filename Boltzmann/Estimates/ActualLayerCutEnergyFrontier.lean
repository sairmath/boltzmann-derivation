module

public import Boltzmann.Estimates.ActualLayerEnergyFrontier
public import Boltzmann.Molecule.LayerCutOriginalBondBoundaries

/-!
# Actual case-two layer-cut energy, with coefficient one

Locked arXiv:2408.07818v3, printed94, equation(9.107).
The carrier is the ACTUAL named layer-cut bottom ends whose retained
original edge is a bond. Its complete port-level classification identifies
the original parent in this layer and the original child strictly below.
The original-edge projection is injective, and these edges are a subset
of the original frontier at threshold layer-1. The proved original energy
frontier therefore bounds their squared velocity sum with coefficient one.

Velocity is transported by the existing literal layer-edge naming. Values
on the synthetic empty-line branch are arbitrary: those edges do not belong
to this case-two carrier. No original edge is merged, no multiplicity or
boundary-energy law is assumed, and isolated empty lines are not charged.
The scalar exponential endpoint is (9.107) for any nonnegative coefficient.
There is no cut-measure or source-identity assertion here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerCutEnergyFrontier

open Classical
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Actual cut bottom ends retaining ORIGINAL bonds, not synthetic empty lines. -/
def caseTwoBottomEnds (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    Finset (data.layerCutMoleculeData wellFormed layer).incidence.Edge :=
  (data.layerCutMoleculeData wellFormed layer).incidence.bottomEndEdges.filter fun named =>
    ∃ edge : data.LayerIncidentEdge layer,
      named = data.layerCutEdgeEquivIdentity layer (Sum.inl edge) ∧
        data.incidence.edgeForm edge.1 = .bond

/-- Literal coordinate transport; arbitrary empty-line values are kept separate. -/
def cutVelocity {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (velocity : data.incidence.Edge → Velocity d)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d) :
    (data.layerCutMoleculeData wellFormed layer).incidence.Edge → Velocity d :=
  fun named => match (data.layerCutEdgeEquivIdentity layer).symm named with
    | .inl edge => velocity edge.1
    | .inr line => emptyVelocity line

@[simp] theorem cutVelocity_retained {d : ℕ} (data : MoleculeData)
    (wellFormed : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (velocity : data.incidence.Edge → Velocity d)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d)
    (edge : data.LayerIncidentEdge layer) :
    cutVelocity data wellFormed layer velocity emptyVelocity
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) = velocity edge.1 := by
  simp only [cutVelocity, Equiv.symm_apply_apply]

/-- Complete original port characterization of a retained case-two bottom end. -/
theorem retained_bottom_bond_iff (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    ((data.layerCutMoleculeData wellFormed layer).incidence.IsBottomEnd
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) ∧
      data.incidence.edgeForm edge.1 = .bond) ↔
    ∃ parent child : data.incidence.Atom,
      data.incidence.ParentVia edge.1 parent child ∧
        data.layers.atomLayer parent = layer ∧ (data.layers.atomLayer child).1 < layer.1 := by
  let raw := (data.layerCutMoleculeData wellFormed layer).incidence
  constructor
  · rintro ⟨bottom, bond⟩
    obtain ⟨endMember, empty | ⟨rawPort, member, side⟩⟩ :=
      (raw.isBottomEnd_iff _).mp bottom
    · have notEmpty := data.layerIncidentEdgeForm_ne_emptyEnd wellFormed layer edge
      change (data.layerCutRawIncidence wellFormed layer
        (data.layerCutInitialLinkCount layer)).edgeForm _ = .emptyEnd at empty
      exact False.elim (notEmpty (by
        simpa only [MoleculeData.layerCutRawIncidence_edgeForm_naming,
          MoleculeData.layerCutEdgeForm_inl] using empty))
    · obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective rawPort
      have namedEdge : data.layerCutEdgeEquivIdentity layer (data.layerPortCutEdge layer port) =
          data.layerCutEdgeEquivIdentity layer (Sum.inl edge) := by
        have copied := (raw.mem_portsOfEdge _ _).mp member
        change (data.layerCutRawIncidence wellFormed layer
          (data.layerCutInitialLinkCount layer)).portEdge _ = _ at copied
        rw [MoleculeData.layerCutRawIncidence_portEdge_naming] at copied
        exact copied
      have originalEdge : data.incidence.portEdge port.1 = edge.1 :=
        (data.layerPortCutEdge_eq_inl_iff layer port edge).mp
          ((data.layerCutEdgeEquivIdentity layer).injective namedEdge)
      have originalSide : data.incidence.portSide port.1 = .bottom := by
        change (data.layerCutRawIncidence wellFormed layer
          (data.layerCutInitialLinkCount layer)).portSide _ = .bottom at side
        simpa only [MoleculeData.layerCutRawIncidence_portSide_naming] using side
      let parent := data.incidence.portAtom port.1
      let child := wellFormed.bondOrientation.childAtom ⟨edge.1, bond⟩
      have parentLayer : data.layers.atomLayer parent = layer := port.2
      have parentIncidence : data.incidence.EdgeAtAtomOnSide parent .bottom edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port.1, rfl, originalSide, originalEdge⟩
      have canonical := wellFormed.bondOrientation.parentVia_endpoints ⟨edge.1, bond⟩
      have via : data.incidence.ParentVia edge.1 parent child :=
        ⟨bond, parentIncidence, canonical.2.2⟩
      have below : (data.layers.atomLayer child).1 ≤ layer.1 := by
        simpa only [parentLayer] using wellFormed.parentLayersMonotone ⟨edge.1, via⟩
      have different : data.layers.atomLayer child ≠ layer := by
        intro equal
        let retainedParent : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
          ⟨parent, (data.layers.mem_atomsAt layer parent).mpr parentLayer⟩
        let retainedChild : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
          ⟨child, (data.layers.mem_atomsAt layer child).mpr equal⟩
        have internal := data.bondInternalToLayer_of_parentVia wellFormed layer edge.1
          retainedParent retainedChild via
        have rawBond : raw.edgeForm (data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) =
            .bond := by
          change (data.layerCutRawIncidence wellFormed layer
            (data.layerCutInitialLinkCount layer)).edgeForm _ = .bond
          rw [MoleculeData.layerCutRawIncidence_edgeForm_naming,
            MoleculeData.layerCutEdgeForm_inl]
          exact data.layerIncidentEdgeForm_internal layer edge internal
        have endForm := (raw.mem_endEdges _).mp endMember
        rw [rawBond] at endForm
        rcases endForm with impossible | impossible | impossible <;> cases impossible
      have strictlyBelow : (data.layers.atomLayer child).1 < layer.1 :=
        lt_of_le_of_ne below (fun equal => different (Subtype.ext equal))
      exact ⟨parent, child, via, parentLayer, strictlyBelow⟩
  · rintro ⟨parent, child, via, parentLayer, childBelow⟩
    have parentMember : parent ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer parent).mpr parentLayer
    have childNotMember : child ∉ data.layers.atomsAt layer := by
      intro member
      have equal := congrArg Subtype.val ((data.layers.mem_atomsAt layer child).mp member)
      exact (ne_of_lt childBelow) equal
    obtain ⟨bottomPort, topPort, bottomAtom, _, bottomEdge, topAtom, _, topEdge⟩ :=
      data.incidence.exists_ports_of_parentVia via
    have crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) edge.1 :=
      ⟨via.1,
        ⟨bottomPort, (data.incidence.mem_portsOfEdge _ _).mpr bottomEdge,
          by simpa only [bottomAtom] using parentMember⟩,
        ⟨topPort, (data.incidence.mem_portsOfEdge _ _).mpr topEdge,
          by simpa only [topAtom] using childNotMember⟩⟩
    exact ⟨data.layerCutCrossingBond_isEndOnSide wellFormed layer
      (data.layerCutInitialLinkCount layer) edge crossing ⟨parent, parentMember⟩ .bottom via.2.1,
      via.1⟩

private def crossingRetained (data : MoleculeData) (layer : AtomLayer data.layers.bounds) :
    Finset (data.LayerIncidentEdge layer) :=
  Finset.univ.filter fun edge => ∃ parent child : data.incidence.Atom,
    data.incidence.ParentVia edge.1 parent child ∧
      data.layers.atomLayer parent = layer ∧ (data.layers.atomLayer child).1 < layer.1

private theorem caseTwoBottomEnds_eq_image (data : MoleculeData)
    (wellFormed : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    caseTwoBottomEnds data wellFormed layer =
      (crossingRetained data layer).image
        (fun edge => (data.layerCutEdgeEquivIdentity layer (Sum.inl edge) :
          (data.layerCutMoleculeData wellFormed layer).incidence.Edge)) := by
  ext named
  constructor
  · intro member
    obtain ⟨bottom, edge, equal, bond⟩ := Finset.mem_filter.mp member
    subst named
    exact Finset.mem_image.mpr ⟨edge, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (retained_bottom_bond_iff data wellFormed layer edge).mp
        ⟨bottom, bond⟩⟩, rfl⟩
  · intro member
    obtain ⟨edge, retained, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨bottom, bond⟩ := (retained_bottom_bond_iff data wellFormed layer edge).mpr
      (Finset.mem_filter.mp retained).2
    exact Finset.mem_filter.mpr ⟨bottom, edge, rfl, bond⟩

/-- No synthetic isolated cut line is a case-two crossing-bond charge. -/
theorem synthetic_not_caseTwo (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (line : data.LayerEmptyEdge layer) :
    data.layerCutEdgeEquivIdentity layer (Sum.inr line) ∉
      caseTwoBottomEnds data wellFormed layer := by
  classical
  intro member
  have inImage := (caseTwoBottomEnds_eq_image data wellFormed layer) ▸ member
  obtain ⟨edge, _, same⟩ := Finset.mem_image.mp inImage
  have impossible := (data.layerCutEdgeEquivIdentity layer).injective same
  cases impossible

/-- The literal case-two bottom-end energy of the ACTUAL layer cut is
bounded by ALL original bottom-end energy, with no multiplicity loss. -/
theorem caseTwo_energy_le_original_bottom
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (layer : AtomLayer data.layers.bounds)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d) :
    (∑ named ∈ caseTwoBottomEnds data wellFormed layer,
      ‖cutVelocity data wellFormed layer velocity emptyVelocity named‖ ^ 2) ≤
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
  let retained := crossingRetained data layer
  let frontier := data.incidence.bondEdges.filter fun edge =>
    ∃ parent child : data.incidence.Atom, data.incidence.ParentVia edge parent child ∧
      layer.1 - 1 < (data.layers.atomLayer parent).1 ∧
        (data.layers.atomLayer child).1 ≤ layer.1 - 1
  have injection : Function.Injective
      (fun edge : data.LayerIncidentEdge layer =>
        (data.layerCutEdgeEquivIdentity layer (Sum.inl edge) :
          (data.layerCutMoleculeData wellFormed layer).incidence.Edge)) := by
    intro first second equal
    exact Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective equal)
  have originalSubset : retained.image Subtype.val ⊆ frontier := by
    intro original member
    obtain ⟨edge, retainedMember, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨parent, child, via, parentLayer, childBelow⟩ :=
      (Finset.mem_filter.mp retainedMember).2
    have childLower := AtomLayer.lower_le (data.layers.atomLayer child)
    have layerPositive : 0 < layer.1 :=
      lt_of_le_of_lt ((Nat.zero_le data.layers.bounds.ellLo).trans childLower) childBelow
    have parentAbove : layer.1 - 1 < (data.layers.atomLayer parent).1 := by
      rw [parentLayer]
      omega
    have childBelowThreshold : (data.layers.atomLayer child).1 ≤ layer.1 - 1 := by omega
    exact Finset.mem_filter.mpr ⟨(data.incidence.mem_bondEdges _).mpr via.1,
      parent, child, via, parentAbove, childBelowThreshold⟩
  have namedSum :
      (∑ named ∈ caseTwoBottomEnds data wellFormed layer,
        ‖cutVelocity data wellFormed layer velocity emptyVelocity named‖ ^ 2) =
        ∑ edge ∈ retained.image Subtype.val, ‖velocity edge‖ ^ 2 := by
    calc
      _ = ∑ named ∈ (crossingRetained data layer).image
          (fun edge => (data.layerCutEdgeEquivIdentity layer (Sum.inl edge) :
            (data.layerCutMoleculeData wellFormed layer).incidence.Edge)),
          ‖cutVelocity data wellFormed layer velocity emptyVelocity named‖ ^ 2 :=
        congrArg (fun edges : Finset (data.layerCutMoleculeData wellFormed layer).incidence.Edge =>
          ∑ named ∈ edges, ‖cutVelocity data wellFormed layer velocity emptyVelocity named‖ ^ 2)
            (caseTwoBottomEnds_eq_image data wellFormed layer)
      _ = ∑ edge ∈ retained,
          ‖cutVelocity data wellFormed layer velocity emptyVelocity
            (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))‖ ^ 2 :=
        Finset.sum_image injection.injOn
      _ = ∑ edge ∈ retained, ‖velocity edge.1‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro edge _
        rw [cutVelocity_retained]
      _ = _ := (Finset.sum_image (s := retained)
        (g := fun edge : data.LayerIncidentEdge layer => edge.1)
        (f := fun edge : data.incidence.Edge => ‖velocity edge‖ ^ 2)
        Subtype.val_injective.injOn).symm
  rw [namedSum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg originalSubset
    (fun edge _ _ => sq_nonneg ‖velocity edge‖)).trans
      (ActualLayerEnergyFrontier.crossing_layer_bond_energy_le_bottom
        data wellFormed presentations velocity localEnergy (layer.1 - 1))

/-- Equation(9.107), with its actual named carrier and any nonnegative
scalar coefficient, follows from the coefficient-one energy inequality. -/
theorem caseTwo_exp_le_original_bottom
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (layer : AtomLayer data.layers.bounds)
    (emptyVelocity : data.LayerEmptyEdge layer → Velocity d)
    {coefficient : ℝ} (nonnegative : 0 ≤ coefficient) :
    Real.exp (coefficient * ∑ named ∈ caseTwoBottomEnds data wellFormed layer,
      ‖cutVelocity data wellFormed layer velocity emptyVelocity named‖ ^ 2) ≤
      Real.exp (coefficient * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (caseTwo_energy_le_original_bottom data wellFormed presentations velocity localEnergy
      layer emptyVelocity) nonnegative)

end

end Boltzmann.Molecule.ActualLayerCutEnergyFrontier
