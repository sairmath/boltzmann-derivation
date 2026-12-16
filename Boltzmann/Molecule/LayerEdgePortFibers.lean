module

public import Boltzmann.Molecule.LayerAtomPortCarriers

/-!
# Exact retained layer-port fibers over original edges

The full and side-resolved fibers keep literal original ports, restricted
by the equality of their owner atom's layer to the selected physical layer.
Explicit equivalences identify these fibers with filtered original edge
port finsets. Pointwise edge arity laws then give the retained counts.
No aggregate identity, synthetic cut edge, induced free/fixed status,
Definition 8.1 identification, or target cut molecule is used.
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

/-- Layer ports lying on one original edge, with all identities retained. -/
abbrev LayerEdgePortFiber (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) :=
  {port : data.LayerPort layer // data.incidence.portEdge port.1 = edge}

/-- The full retained fiber on one specified original side of an edge. -/
abbrev LayerEdgePortSideFiber (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side) :=
  {port : data.LayerPort layer //
    data.incidence.portEdge port.1 = edge ∧ data.incidence.portSide port.1 = side}

/-- Exactly the original edge ports whose owner atoms occupy this layer. -/
def layerEdgePorts (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) :
    Finset data.incidence.Port :=
  (data.incidence.portsOfEdge edge).filter fun port =>
    data.layers.atomLayer (data.incidence.portAtom port) = layer

/-- Exactly the original side fiber restricted by the same atom-layer predicate. -/
def layerEdgePortsOnSide (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side) :
    Finset data.incidence.Port :=
  (data.incidence.portsOfEdgeOnSide edge side).filter fun port =>
    data.layers.atomLayer (data.incidence.portAtom port) = layer

@[simp] theorem layerEdgePorts_mem (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (port : data.incidence.Port) :
    port ∈ data.layerEdgePorts layer edge ↔
      data.incidence.portEdge port = edge ∧
        data.layers.atomLayer (data.incidence.portAtom port) = layer := by
  simp [layerEdgePorts]

@[simp] theorem layerEdgePortsOnSide_mem (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side)
    (port : data.incidence.Port) :
    port ∈ data.layerEdgePortsOnSide layer edge side ↔
      (data.incidence.portEdge port = edge ∧ data.incidence.portSide port = side) ∧
        data.layers.atomLayer (data.incidence.portAtom port) = layer := by
  simp only [layerEdgePortsOnSide, Finset.mem_filter,
    data.incidence.mem_portsOfEdgeOnSide]

/-- Forget only the layer proof; the entire original retained edge fiber remains. -/
def layerEdgePortFiberEquiv (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) :
    data.LayerEdgePortFiber layer edge ≃
      {port : data.incidence.Port // port ∈ data.layerEdgePorts layer edge} where
  toFun port := ⟨port.1.1,
    (data.layerEdgePorts_mem layer edge port.1.1).mpr ⟨port.2, port.1.2⟩⟩
  invFun port := by
    have retained := (data.layerEdgePorts_mem layer edge port.1).mp port.2
    exact ⟨⟨port.1, retained.2⟩, retained.1⟩
  left_inv port := Subtype.ext (Subtype.ext rfl)
  right_inv port := Subtype.ext rfl

@[simp] theorem layerEdgePortFiberEquiv_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (port : data.LayerEdgePortFiber layer edge) :
    (data.layerEdgePortFiberEquiv layer edge port).1 = port.1.1 := rfl

@[simp] theorem layerEdgePortFiberEquiv_symm_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (port : {port : data.incidence.Port // port ∈ data.layerEdgePorts layer edge}) :
    ((data.layerEdgePortFiberEquiv layer edge).symm port).1.1 = port.1 := rfl

/-- Side restriction preserves all and only the actual retained side ports. -/
def layerEdgePortSideFiberEquiv (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side) :
    data.LayerEdgePortSideFiber layer edge side ≃
      {port : data.incidence.Port // port ∈ data.layerEdgePortsOnSide layer edge side} where
  toFun port := ⟨port.1.1,
    (data.layerEdgePortsOnSide_mem layer edge side port.1.1).mpr
      ⟨port.2, port.1.2⟩⟩
  invFun port := by
    have retained := (data.layerEdgePortsOnSide_mem layer edge side port.1).mp port.2
    exact ⟨⟨port.1, retained.2⟩, retained.1⟩
  left_inv port := Subtype.ext (Subtype.ext rfl)
  right_inv port := Subtype.ext rfl

@[simp] theorem layerEdgePortSideFiberEquiv_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side)
    (port : data.LayerEdgePortSideFiber layer edge side) :
    (data.layerEdgePortSideFiberEquiv layer edge side port).1 = port.1.1 := rfl

@[simp] theorem layerEdgePortSideFiberEquiv_symm_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side)
    (port : {port : data.incidence.Port //
      port ∈ data.layerEdgePortsOnSide layer edge side}) :
    ((data.layerEdgePortSideFiberEquiv layer edge side).symm port).1.1 = port.1 := rfl

theorem layerEdgePortFiber_card (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) :
    Fintype.card (data.LayerEdgePortFiber layer edge) =
      (data.layerEdgePorts layer edge).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (data.layerEdgePortFiberEquiv layer edge)

theorem layerEdgePortSideFiber_card (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge) (side : Side) :
    Fintype.card (data.LayerEdgePortSideFiber layer edge side) =
      (data.layerEdgePortsOnSide layer edge side).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (data.layerEdgePortSideFiberEquiv layer edge side)

/-- If each actual port is based in the layer, the retained finset is exactly original. -/
theorem layerEdgePorts_eq_of_allRetained (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (retained : ∀ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) = layer) :
    data.layerEdgePorts layer edge = data.incidence.portsOfEdge edge :=
  Finset.filter_eq_self.mpr retained

/-- No incidence at the selected layer means an exactly empty retained finset. -/
theorem layerEdgePorts_eq_empty_of_absent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (absent : ∀ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) ≠ layer) :
    data.layerEdgePorts layer edge = ∅ :=
  Finset.filter_eq_empty_iff.mpr absent

theorem layerEdgePortFiber_card_of_absent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.incidence.Edge)
    (absent : ∀ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) ≠ layer) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = 0 := by
  rw [data.layerEdgePortFiber_card,
    data.layerEdgePorts_eq_empty_of_absent layer edge absent]
  rfl

/-- An original bond with both original ports retained has exactly two ports. -/
theorem layerEdgePortFiber_card_of_bond_allRetained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (bond : data.incidence.edgeForm edge = .bond)
    (retained : ∀ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) = layer) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = 2 := by
  rw [data.layerEdgePortFiber_card,
    data.layerEdgePorts_eq_of_allRetained layer edge retained]
  exact h.bondsHaveTwoPorts edge bond

/-- Each original side of a fully retained bond has its original unique port. -/
theorem layerEdgePortSideFiber_card_of_bond_allRetained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (bond : data.incidence.edgeForm edge = .bond)
    (retained : ∀ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) = layer) (side : Side) :
    Fintype.card (data.LayerEdgePortSideFiber layer edge side) = 1 := by
  rw [data.layerEdgePortSideFiber_card]
  have same : data.layerEdgePortsOnSide layer edge side =
      data.incidence.portsOfEdgeOnSide edge side := by
    apply Finset.filter_eq_self.mpr
    intro port member
    exact retained port
      ((data.incidence.mem_portsOfEdge edge port).mpr
        ((data.incidence.mem_portsOfEdgeOnSide edge side port).mp member).1)
  rw [same]
  cases side with
  | bottom => exact h.bondOrientation.bottomPort_card edge bond
  | top => exact h.bondOrientation.topPort_card edge bond

/-- An original two-port bond with a retained port and an omitted port
retains exactly one port. Both witnesses refer to this same actual edge. -/
theorem layerEdgePortFiber_card_of_bond_crossing (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (bond : data.incidence.edgeForm edge = .bond)
    (retained : ∃ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) = layer)
    (omitted : ∃ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) ≠ layer) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = 1 := by
  rw [data.layerEdgePortFiber_card]
  obtain ⟨kept, keptEdge, keptLayer⟩ := retained
  obtain ⟨lost, lostEdge, lostLayer⟩ := omitted
  have positive : 0 < (data.layerEdgePorts layer edge).card :=
    Finset.card_pos.mpr ⟨kept, Finset.mem_filter.mpr ⟨keptEdge, keptLayer⟩⟩
  have strict : data.layerEdgePorts layer edge ⊂ data.incidence.portsOfEdge edge := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro equal
    have lostRetained : lost ∈ data.layerEdgePorts layer edge := by
      rw [equal]
      exact lostEdge
    exact lostLayer (Finset.mem_filter.mp lostRetained).2
  have less := Finset.card_lt_card strict
  have originalCard := h.bondsHaveTwoPorts edge bond
  omega

/-- A retained original nonempty end keeps its unique original incidence;
this is only an arity statement and does not assign a temporal end status. -/
theorem layerEdgePortFiber_card_of_nonemptyEnd_retained (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (status : EndStatus)
    (form : data.incidence.edgeForm edge = .nonemptyEnd status)
    (retained : ∃ port ∈ data.incidence.portsOfEdge edge,
      data.layers.atomLayer (data.incidence.portAtom port) = layer) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = 1 := by
  rw [data.layerEdgePortFiber_card]
  obtain ⟨port, hedge, hlayer⟩ := retained
  have positive : 0 < (data.layerEdgePorts layer edge).card :=
    Finset.card_pos.mpr ⟨port, Finset.mem_filter.mpr ⟨hedge, hlayer⟩⟩
  have subset : data.layerEdgePorts layer edge ⊆ data.incidence.portsOfEdge edge :=
    Finset.filter_subset _ _
  have le := Finset.card_le_card subset
  have originalCard := h.nonemptyEndsHaveOnePort edge status form
  omega

/-- An original empty end has no retained atomic ports at any layer. -/
theorem layerEdgePortFiber_card_of_emptyEnd (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.Edge) (form : data.incidence.edgeForm edge = .emptyEnd) :
    Fintype.card (data.LayerEdgePortFiber layer edge) = 0 := by
  rw [data.layerEdgePortFiber_card, layerEdgePorts,
    data.incidence.portsOfEdge_eq_empty_of_emptyEnd h.emptyEndsHaveNoPorts form]
  simp

end

end Boltzmann.Molecule.MoleculeData
