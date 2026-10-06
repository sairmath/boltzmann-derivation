module

public import Boltzmann.Molecule.Cutting.ToyCutLayerData
public import Boltzmann.Molecule.Cutting.ToyCutLinkEnds
public import Boltzmann.Molecule.Cutting.ToyCutIncidence

/-!
# Actual layer assignments for the complete C-cut

The raw carrier is the actual complete cut followed by serial-component
relining. Atom layers and bounds are inherited. A retained old end keeps its
old endpoint layer; a new cut end receives the layer of its unique incident
atom (a physical finish for a new top end). This is an explicit valid storage
convention for the ends created by Definition 8.3, not a claim that the paper
uniquely fixes their numerical layers.

The path certificate is derived by the separate cut line construction.
The layer certificate below is proved from the original molecule's layers,
actual parent reflection, and actual endpoint incidences. No target lifespan
or layer well-formedness certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem cut_empty_original (M : RawIncidence) (A : Finset M.Atom)
    (edge : (M.toyCutRaw A).toyCutReline.Edge)
    (empty : (M.toyCutRaw A).toyCutReline.edgeForm edge = .emptyEnd) :
    M.edgeForm (M.toyCutEdgeEquiv A edge).val.1 = .emptyEnd := by
  change (M.toyCutRaw A).edgeForm edge = .emptyEnd at empty
  rw [M.toyCutRaw_edgeForm] at empty
  split at empty
  · contradiction
  · exact empty

private theorem cut_new_bottom_port (M : RawIncidence) (A : Finset M.Atom)
    (edge : (M.toyCutRaw A).toyCutReline.BottomEnd)
    (newEnd : ¬ M.IsBottomEnd (M.toyCutEdgeEquiv A edge.val).val.1) :
    ∃ p : M.Port, (M.toyCutRaw A).portEdge p = edge.val ∧ M.portSide p = .bottom := by
  rcases ((M.toyCutRaw A).toyCutReline.isBottomEnd_iff edge.val).mp edge.property with
    ⟨_, empty | ⟨p, member, side⟩⟩
  · exact False.elim (newEnd (M.isBottomEnd_of_emptyEnd (cut_empty_original M A _ empty)))
  · exact ⟨p, ((M.toyCutRaw A).mem_portsOfEdge _ p).mp member, side⟩

private theorem cut_new_top_port (M : RawIncidence) (A : Finset M.Atom)
    (edge : (M.toyCutRaw A).toyCutReline.TopEnd)
    (newEnd : ¬ M.IsTopEnd (M.toyCutEdgeEquiv A edge.val).val.1) :
    ∃ p : M.Port, (M.toyCutRaw A).portEdge p = edge.val ∧ M.portSide p = .top := by
  rcases ((M.toyCutRaw A).toyCutReline.isTopEnd_iff edge.val).mp edge.property with
    ⟨_, empty | ⟨p, member, side⟩⟩
  · exact False.elim (newEnd (M.isTopEnd_of_emptyEnd (cut_empty_original M A _ empty)))
  · exact ⟨p, ((M.toyCutRaw A).mem_portsOfEdge _ p).mp member, side⟩

private theorem end_port_atom_eq (N : RawIncidence) (hpath : N.LinePathWellFormed)
    (edge : N.Edge) (hend : edge ∈ N.endEdges) (atom : N.Atom) (side : Side)
    (incident : N.EdgeAtAtomOnSide atom side edge) (p : N.Port)
    (hp : N.portEdge p = edge) : N.portAtom p = atom := by
  obtain ⟨q, hqAtom, _, hqEdge⟩ := (N.edgeAtAtomOnSide_iff atom side edge).mp incident
  have eq : p = q := Finset.card_le_one.mp
    (N.card_portsOfEdge_le_one_of_mem_endEdges hpath hend)
      p ((N.mem_portsOfEdge edge p).mpr hp) q ((N.mem_portsOfEdge edge q).mpr hqEdge)
  exact (congrArg N.portAtom eq).trans hqAtom

namespace MoleculeData

/-- The actual cut bottom end inherits an old start if present; otherwise
its new start is the physical layer of its actual incident atom. -/
def toyCutBottomLayer (data : MoleculeData) (A : Finset data.incidence.Atom)
    (edge : (data.incidence.toyCutRaw A).toyCutReline.BottomEnd) :
    AtomLayer data.layers.bounds :=
  if old : data.incidence.IsBottomEnd (data.incidence.toyCutEdgeEquiv A edge.val).val.1 then
    data.layers.startLayerOfBottomEnd ⟨_, old⟩
  else data.layers.atomLayer (data.incidence.portAtom
    (cut_new_bottom_port data.incidence A edge old).choose)

/-- The actual cut top end inherits an old finish if present; a new top end
gets a physical finish at its incident atom, never a new root sentinel. -/
def toyCutTopLayer (data : MoleculeData) (A : Finset data.incidence.Atom)
    (edge : (data.incidence.toyCutRaw A).toyCutReline.TopEnd) :
    FinishLayer data.layers.bounds :=
  if old : data.incidence.IsTopEnd (data.incidence.toyCutEdgeEquiv A edge.val).val.1 then
    data.layers.finishLayerOfTopEnd ⟨_, old⟩
  else .physical (data.layers.atomLayer (data.incidence.portAtom
    (cut_new_top_port data.incidence A edge old).choose))

/-- Layer data on the actual split serial lines, retaining the original
bounds and every original atom layer. -/
def toyCutLayers (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) : LayerData (data.incidence.toyCutIncidence A) :=
  (data.incidence.toyCutIncidence A).toyCutEndpointLayers
    (data.incidence.toyCutIncidence_linePathWellFormed A
      hdata.linePathWellFormed hdata.parentAcyclic).lineEnds
    data.layers.bounds data.layers.atomLayer (data.toyCutBottomLayer A) (data.toyCutTopLayer A)

/-- Atom layers are literally inherited on the original atom carrier. -/
@[simp] theorem toyCutLayers_atomLayer (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (atom : data.incidence.Atom) :
    (data.toyCutLayers hdata A).atomLayer atom = data.layers.atomLayer atom := rfl

/-- The actual split-line layer assignments satisfy the original layer
certificate, using only the original molecule certificate and the separately
constructed cut line paths. -/
theorem toyCutLayers_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) : (data.toyCutLayers hdata A).WellFormed := by
  let hpath := data.incidence.toyCutIncidence_linePathWellFormed A
    hdata.linePathWellFormed hdata.parentAcyclic
  apply RawIncidence.toyCutEndpointLayers_wellFormed _ hpath data.layers.bounds
    data.layers.atomLayer (data.toyCutBottomLayer A) (data.toyCutTopLayer A)
  · intro parent child hp
    exact hdata.parentLayersMonotone (data.incidence.toyCutRaw_parent_original A hp)
  · intro edge atom incident
    unfold toyCutBottomLayer
    split
    · rename_i old
      have original := data.incidence.toyCutRaw_edgeAtAtomOnSide_original A incident
      obtain ⟨p, ha, _, he⟩ :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp original
      exact (hdata.atomsWithinLifespans
        ⟨p, ha, congrArg data.incidence.lineOfEdge he⟩).1
    · rename_i newEnd
      have same := end_port_atom_eq _ hpath edge.val
        (((data.incidence.toyCutRaw A).toyCutReline.isBottomEnd_iff _).mp edge.property).1
        atom .bottom incident _ (cut_new_bottom_port data.incidence A edge newEnd).choose_spec.1
      change (data.layers.atomLayer (data.incidence.portAtom _)).val ≤ _
      rw [same]
  · intro edge atom incident
    unfold toyCutTopLayer
    split
    · rename_i old
      have original := data.incidence.toyCutRaw_edgeAtAtomOnSide_original A incident
      obtain ⟨p, ha, _, he⟩ :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp original
      exact (hdata.atomsWithinLifespans
        ⟨p, ha, congrArg data.incidence.lineOfEdge he⟩).2
    · rename_i newEnd
      have same := end_port_atom_eq _ hpath edge.val
        (((data.incidence.toyCutRaw A).toyCutReline.isTopEnd_iff _).mp edge.property).1
        atom .top incident _ (cut_new_top_port data.incidence A edge newEnd).choose_spec.1
      change (FinishLayer.physical (data.layers.atomLayer (data.incidence.portAtom _))).Contains _
      rw [same]
      exact le_rfl

/-- Every retained old bottom end keeps its original start layer, including
the original empty ends used by initial links. -/
@[simp] theorem toyCutLayers_start_retained (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : data.incidence.BottomEnd) :
    (data.toyCutLayers hdata A).startLayerOfBottomEnd
      (data.incidence.toyCutBottomEndEmbedding A hdata.linePathWellFormed edge) =
        data.layers.startLayerOfBottomEnd edge := by
  unfold toyCutLayers
  rw [RawIncidence.toyCutEndpointLayers_startLayerOfBottomEnd]
  simp only [toyCutBottomLayer, data.incidence.toyCutBottomEndEmbedding_original]
  simp only [edge.property, dite_true]

/-- Every retained old top end keeps its original finish and hence its
original root/nonroot status. -/
@[simp] theorem toyCutLayers_finish_retained (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : data.incidence.TopEnd) :
    (data.toyCutLayers hdata A).finishLayerOfTopEnd
      (data.incidence.toyCutTopEndEmbedding A hdata.linePathWellFormed edge) =
        data.layers.finishLayerOfTopEnd edge := by
  unfold toyCutLayers
  rw [RawIncidence.toyCutEndpointLayers_finishLayerOfTopEnd]
  simp only [toyCutTopLayer, data.incidence.toyCutTopEndEmbedding_original]
  simp only [edge.property, dite_true]

end MoleculeData
end
end Boltzmann.Molecule
