module

public import Boltzmann.Molecule.LayerCutEdgeForms
public import Boltzmann.Molecule.LayerEdgePortFibers

/-!
# Exact arity of the actual temporal-layer edge carrier

The full fiber of the actual layer port-to-edge map is transported to the
same original edge's retained port fiber. The original induced-form
specification supplies each arity case: both bond ports retained, exactly
one crossing-bond port retained, or the original nonempty end retained.
The synthetic induced empty-line branch has no atomic ports. Both sides
of an actual retained bond preserve their unique original incidence.

No target molecule, target well-formedness, assumed form/count bridge, or
aggregate count identity occurs in these proofs.
-/

@[expose] public section

/-!
Source: Definition 3.1, pages 25--27; Definitions 3.18--3.20, pages 31--32;
and the layer merge preceding (5.88), pages 57--58 with Figure 11, of the
locked arXiv:2408.07818v3 paper. Retained edge forms additionally use the
ordinary sub-molecule rule in Definition 8.1(3), pages 67--68, not the
separate asymmetric operation of Definition 8.3. Full reverse coverage
and a standalone well-formed temporal layer molecule remain unproved.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The complete actual cut-edge fiber equals the same original edge's
retained fiber; the existing raw-port bridge is used in both directions. -/
def layerCutPortFiberEquivRetained (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = Sum.inl edge} ≃
      data.LayerEdgePortFiber layer edge.1 :=
  (data.layerCutPortFiberEquiv layer edge).trans
    { toFun := fun port => ⟨⟨port.1, port.2.2⟩, port.2.1⟩
      invFun := fun port => ⟨port.1.1, port.2, port.1.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

@[simp] theorem layerCutPortFiberEquivRetained_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (port : {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = Sum.inl edge}) :
    (data.layerCutPortFiberEquivRetained layer edge port).1.1 = port.1.1 := rfl

/-- Side restriction keeps the very same actual layer port and original side. -/
def layerCutPortSideFiberEquivRetained (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (side : Side) :
    {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = Sum.inl edge ∧
        data.incidence.portSide port.1 = side} ≃
      data.LayerEdgePortSideFiber layer edge.1 side where
  toFun port := ⟨port.1,
    (data.layerPortCutEdge_eq_inl_iff layer port.1 edge).mp port.2.1, port.2.2⟩
  invFun port := ⟨port.1,
    (data.layerPortCutEdge_eq_inl_iff layer port.1 edge).mpr port.2.1, port.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def formPortCount : EdgeForm → ℕ
  | .bond => 2
  | .nonemptyEnd _ => 1
  | .emptyEnd => 0

private theorem retainedFiber_card_of_spec (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (form : EdgeForm)
    (specified : AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge form) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = formPortCount form := by
  cases specified with
  | internalBond internal =>
      exact data.layerEdgePortFiber_card_of_bond_allRetained h layer edge
        internal.1 (fun port member =>
          (data.layers.mem_atomsAt layer _).mp (internal.2 port member))
  | crossingBond crossing =>
      apply data.layerEdgePortFiber_card_of_bond_crossing h layer edge crossing.1
      · rcases crossing.2.1 with ⟨port, member, retained⟩
        exact ⟨port, member, (data.layers.mem_atomsAt layer _).mp retained⟩
      · rcases crossing.2.2 with ⟨port, member, omitted⟩
        exact ⟨port, member, fun retained =>
          omitted ((data.layers.mem_atomsAt layer _).mpr retained)⟩
  | inheritedEnd notBond meets =>
      cases original : data.incidence.edgeForm edge with
      | bond => exact False.elim (notBond original)
      | nonemptyEnd status =>
          apply data.layerEdgePortFiber_card_of_nonemptyEnd_retained h layer
            edge status original
          rcases meets with ⟨port, hedge, retained⟩
          exact ⟨port, (data.incidence.mem_portsOfEdge edge port).mpr hedge,
            (data.layers.mem_atomsAt layer _).mp retained⟩
      | emptyEnd =>
          exact data.layerEdgePortFiber_card_of_emptyEnd h layer edge original

/-- The complete actual port fiber has the arity of its actual assigned form. -/
theorem layerCutPortFiber_card (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = edge} =
      match data.layerCutEdgeForm layer edge with
      | .bond => 2
      | .nonemptyEnd _ => 1
      | .emptyEnd => 0 := by
  cases edge with
  | inl retained =>
      rw [Fintype.card_congr (data.layerCutPortFiberEquivRetained layer retained),
        layerCutEdgeForm_inl]
      have count := retainedFiber_card_of_spec data h layer retained.1 _
        (data.layerIncidentEdgeForm_spec layer retained)
      revert count
      cases data.layerIncidentEdgeForm layer retained <;> simp [formPortCount]
  | inr empty =>
      change Fintype.card {port : data.LayerPort layer //
        data.layerPortCutEdge layer port = Sum.inr empty} = 0
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun port => data.layerPortCutEdge_ne_inr layer port.1 empty port.2⟩

/-- An actual cut bond has exactly two actual layer ports. -/
theorem layerCutPortFiber_card_of_bond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer)
    (bond : data.layerCutEdgeForm layer edge = .bond) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = edge} = 2 := by
  simpa only [bond] using data.layerCutPortFiber_card h layer edge

/-- Every actual free or fixed nonempty cut end has one actual layer port. -/
theorem layerCutPortFiber_card_of_nonemptyEnd (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer) (status : EndStatus)
    (nonempty : data.layerCutEdgeForm layer edge = .nonemptyEnd status) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = edge} = 1 := by
  simpa only [nonempty] using data.layerCutPortFiber_card h layer edge

/-- An actual cut empty end has no actual layer ports. -/
theorem layerCutPortFiber_card_of_emptyEnd (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer)
    (empty : data.layerCutEdgeForm layer edge = .emptyEnd) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = edge} = 0 := by
  simpa only [empty] using data.layerCutPortFiber_card h layer edge

/-- Each side of an actual cut bond has its unique original incidence. -/
theorem layerCutPortSideFiber_card_of_bond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerCutEdge layer)
    (bond : data.layerCutEdgeForm layer edge = .bond) (side : Side) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = edge ∧
        data.incidence.portSide port.1 = side} = 1 := by
  cases edge with
  | inr empty => exact False.elim (EdgeForm.noConfusion bond)
  | inl retained =>
      rw [Fintype.card_congr
        (data.layerCutPortSideFiberEquivRetained layer retained side)]
      have internalOfSpec : ∀ form,
          AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) retained.1 form →
          form = .bond →
            BondInternalToAtomSubmolecule data (data.layers.atomsAt layer) retained.1 := by
        intro form specified equal
        cases specified with
        | internalBond internal => exact internal
        | crossingBond _ => exact False.elim (EdgeForm.noConfusion equal)
        | inheritedEnd notBond _ => exact False.elim (notBond equal)
      have internal := internalOfSpec _
        (data.layerIncidentEdgeForm_spec layer retained) bond
      exact data.layerEdgePortSideFiber_card_of_bond_allRetained h layer
        retained.1 internal.1 (fun port member =>
          (data.layers.mem_atomsAt layer _).mp (internal.2 port member)) side

end

end Boltzmann.Molecule.MoleculeData
