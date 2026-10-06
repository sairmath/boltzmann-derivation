module

public import Boltzmann.Molecule.LayerAtomPortCarriers
public import Boltzmann.Molecule.Submolecule

/-!
# Literal edge carriers for temporal layer recovery

The retained branch keeps exactly original edges meeting the actual layer
atom set. The empty branch uses the existing IsInducedEmptyLineAt carrier:
one empty slot per ACTUAL occurring raw line having no layer atom.
This includes ambient nonempty lines through an atom-free layer.

Both branches have actual owners in ExactLayerLine. The complete owner
fiber of each induced empty line is proved to be a singleton, and no
retained layer port can land there. No path well-formedness, standalone
cut molecule, or reverse equation-(5.88) coverage is claimed here.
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

/-- Original edge identities meeting the selected physical layer. -/
abbrev LayerIncidentEdge (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  RetainedSubmoleculeEdge data (data.layers.atomsAt layer)

/-- Exactly the existing induced-layer empty-line convention, with raw identity. -/
abbrev LayerEmptyEdge (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {line : data.incidence.Line // data.IsInducedEmptyLineAt layer line}

/-- The two disjoint edge branches for literal temporal-layer recovery. -/
abbrev LayerCutEdge (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  data.LayerIncidentEdge layer ⊕ data.LayerEmptyEdge layer

/-- Every actual retained port keeps its original edge in the retained branch. -/
def layerPortCutEdge (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    data.LayerCutEdge layer :=
  Sum.inl ⟨data.incidence.portEdge port.1,
    ⟨port.1, rfl, (data.layers.mem_atomsAt layer _).mpr port.2⟩⟩

/-- Its retained raw edge is not renamed or identified with another edge. -/
theorem layerPortCutEdge_eq_inl_iff (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer)
    (edge : data.LayerIncidentEdge layer) :
    data.layerPortCutEdge layer port = Sum.inl edge ↔
      data.incidence.portEdge port.1 = edge.1 := by
  change Sum.inl _ = Sum.inl edge ↔ _
  rw [Sum.inl.injEq, Subtype.ext_iff]

/-- No actual retained port is incident to any synthetic empty edge. -/
theorem layerPortCutEdge_ne_inr (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer)
    (edge : data.LayerEmptyEdge layer) :
    data.layerPortCutEdge layer port ≠ Sum.inr edge := by
  simp [layerPortCutEdge]

/-- Original ownership of a retained edge lies in the actual occurring carrier. -/
def layerIncidentEdgeLine (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    data.ExactLayerLine layer :=
  ⟨data.incidence.lineOfEdge edge.1, by
    rcases edge.2 with ⟨port, hedge, hatom⟩
    exact (data.exactLayerLineOfAtomOnLine h layer (data.incidence.portAtom port)
      ((data.layers.mem_atomsAt layer _).mp hatom)
      (data.incidence.lineOfEdge edge.1)
      ⟨port, rfl, congrArg data.incidence.lineOfEdge hedge⟩).2⟩

@[simp] theorem layerIncidentEdgeLine_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer) :
    (data.layerIncidentEdgeLine h layer edge).1 =
      data.incidence.lineOfEdge edge.1 := rfl

/-- The whole two-branch edge carrier has literal occurring-line owners. -/
def layerCutEdgeLine (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    data.LayerCutEdge layer → data.ExactLayerLine layer
  | .inl edge => data.layerIncidentEdgeLine h layer edge
  | .inr line => ⟨line.1, line.2.1⟩

@[simp] theorem layerCutEdgeLine_inl_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer) :
    (data.layerCutEdgeLine h layer (.inl edge)).1 =
      data.incidence.lineOfEdge edge.1 := rfl

@[simp] theorem layerCutEdgeLine_inr_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerEmptyEdge layer) :
    (data.layerCutEdgeLine h layer (.inr edge)).1 = edge.1 := rfl

/-- The edge owner of every actual layer port is its already proved line owner. -/
theorem layerCutEdgeLine_port (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : data.LayerPort layer) :
    data.layerCutEdgeLine h layer (data.layerPortCutEdge layer port) =
      data.layerPortLine h layer port := Subtype.ext rfl

/-- Every retained original edge has an actual atom in this layer on its owner. -/
theorem layerIncidentEdgeLine_intersects (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerIncidentEdge layer) :
    data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer)
      (data.layerIncidentEdgeLine h layer edge).1 := by
  rcases edge.2 with ⟨port, hedge, hatom⟩
  exact ⟨data.incidence.portAtom port, hatom,
    ⟨port, rfl, congrArg data.incidence.lineOfEdge hedge⟩⟩

/-- All actual occurring lines have an edge in the complete candidate carrier. -/
theorem layerCutEdgeLine_surjective (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Surjective (data.layerCutEdgeLine h layer) := by
  classical
  intro line
  by_cases intersects : data.incidence.LineIntersectsAtomSet
      (data.layers.atomsAt layer) line.1
  · rcases intersects with ⟨atom, hatom, port, hportAtom, howner⟩
    let edge : data.LayerIncidentEdge layer :=
      ⟨data.incidence.portEdge port, ⟨port, rfl, by simpa [hportAtom] using hatom⟩⟩
    exact ⟨.inl edge, Subtype.ext howner⟩
  · exact ⟨.inr ⟨line.1, line.2, intersects⟩, Subtype.ext rfl⟩

/-- The complete fiber over an induced empty line contains only its ONE
empty slot, not an arbitrary number of original empty edges or fragments. -/
theorem layerCutEdge_eq_empty_of_owner (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.LayerEmptyEdge layer) (edge : data.LayerCutEdge layer)
    (owner : (data.layerCutEdgeLine h layer edge).1 = line.1) :
    edge = Sum.inr line := by
  cases edge with
  | inl retained =>
      have intersects := data.layerIncidentEdgeLine_intersects h layer retained
      rw [show (data.layerIncidentEdgeLine h layer retained).1 = line.1 from owner]
        at intersects
      exact False.elim (line.2.2 intersects)
  | inr empty =>
      exact congrArg Sum.inr (Subtype.ext owner)

/-- Explicit whole-fiber equivalence for every induced empty line. -/
def layerEmptyEdgeFiberEquivUnit (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.LayerEmptyEdge layer) :
    {edge : data.LayerCutEdge layer //
      (data.layerCutEdgeLine h layer edge).1 = line.1} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.inr line, rfl⟩
  left_inv edge := Subtype.ext
    (data.layerCutEdge_eq_empty_of_owner h layer line edge.1 edge.2).symm
  right_inv value := by cases value; rfl

/-- Both directions of the singleton-fiber bridge select the actual empty slot. -/
@[simp] theorem layerEmptyEdgeFiberEquivUnit_symm (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.LayerEmptyEdge layer) :
    ((data.layerEmptyEdgeFiberEquivUnit h layer line).symm ()).1 =
      Sum.inr line := rfl

/-- Exact raw-identity fiber bridge at a retained original edge. -/
def layerCutPortFiberEquiv (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer) :
    {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = Sum.inl edge} ≃
      {port : data.incidence.Port //
        data.incidence.portEdge port = edge.1 ∧
          data.layers.atomLayer (data.incidence.portAtom port) = layer} where
  toFun port := ⟨port.1.1,
    (data.layerPortCutEdge_eq_inl_iff layer port.1 edge).mp port.2, port.1.2⟩
  invFun port := ⟨⟨port.1, port.2.2⟩,
    (data.layerPortCutEdge_eq_inl_iff layer ⟨port.1, port.2.2⟩ edge).mpr port.2.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp] theorem layerCutPortFiberEquiv_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (port : {port : data.LayerPort layer //
      data.layerPortCutEdge layer port = Sum.inl edge}) :
    (data.layerCutPortFiberEquiv layer edge port).1 = port.1.1 := rfl

@[simp] theorem layerCutPortFiberEquiv_symm_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (port : {port : data.incidence.Port //
      data.incidence.portEdge port = edge.1 ∧
        data.layers.atomLayer (data.incidence.portAtom port) = layer}) :
    ((data.layerCutPortFiberEquiv layer edge).symm port).1.1 = port.1 := rfl

end

end Boltzmann.Molecule.MoleculeData
