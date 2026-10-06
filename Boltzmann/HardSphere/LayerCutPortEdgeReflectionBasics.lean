module

public import Boltzmann.HardSphere.LayerCutTaggedAtomPorts
public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift

/-!
# Pointwise prerequisites for reverse cut-port edge recovery

The actual original port fibers distinguish bonds from both end forms and
identify ports on a fixed side of a bond. Fixed cut naming preserves exact
edge identity within one physical piece, and the complete tagged-port map
retains its actual atom layer. No reverse kernel or target edge equivalence
is assumed. Source: Definition 3.1, printed pages 25--27, and the literal
layer merge (5.87)--(5.88), printed pages 57--58.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Two distinct actual ports of one edge exclude both end forms. -/
theorem edgeForm_bond_of_distinct_ports (M : RawIncidence)
    (nonemptyArity : M.NonemptyEndsHaveOnePort)
    (emptyArity : M.EmptyEndsHaveNoPorts) (first second : M.Port)
    (distinct : first ≠ second) (same : M.portEdge first = M.portEdge second) :
    M.edgeForm (M.portEdge first) = .bond := by
  have firstMem : first ∈ M.portsOfEdge (M.portEdge first) := by simp
  have secondMem : second ∈ M.portsOfEdge (M.portEdge first) := by simpa using same.symm
  cases form : M.edgeForm (M.portEdge first) with
  | bond => rfl
  | nonemptyEnd status =>
      exact False.elim (distinct ((Finset.card_eq_one_iff_existsUnique.mp
        (nonemptyArity (M.portEdge first) status form)).unique firstMem secondMem))
  | emptyEnd =>
      rw [M.portsOfEdge_eq_empty_of_emptyEnd emptyArity form] at firstMem
      exact False.elim (Finset.notMem_empty first firstMem)

/-- The complete actual side fiber identifies two ports of the same bond. -/
theorem bond_ports_eq_of_edge_side (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (edge : M.Edge)
    (form : M.edgeForm edge = .bond) (first second : M.Port)
    (firstEdge : M.portEdge first = edge) (secondEdge : M.portEdge second = edge)
    (side : M.portSide first = M.portSide second) : first = second := by
  have card : (M.portsOfEdgeOnSide edge (M.portSide first)).card = 1 := by
    cases M.portSide first with
    | bottom => exact orientation.bottomPort_card edge form
    | top => exact orientation.topPort_card edge form
  exact (Finset.card_eq_one_iff_existsUnique.mp card).unique
    ((M.mem_portsOfEdgeOnSide edge _ first).mpr ⟨firstEdge, rfl⟩)
    ((M.mem_portsOfEdgeOnSide edge _ second).mpr ⟨secondEdge, side.symm⟩)

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Exact original edge identity gives exact named cut-edge identity for
two actual ports retained in the same physical layer. -/
theorem layerCutPortEdge_named_eq_of_eq (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : (data.layerCutMoleculeData h layer).incidence.Port)
    (same : data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm first).1 =
      data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm second).1) :
    (data.layerCutMoleculeData h layer).incidence.portEdge first =
      (data.layerCutMoleculeData h layer).incidence.portEdge second := by
  obtain ⟨firstOriginal, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective first
  obtain ⟨secondOriginal, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective second
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at same
  change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge _ =
    (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge _
  rw [data.layerCutRawIncidence_portEdge_naming, data.layerCutRawIncidence_portEdge_naming]
  apply congrArg (data.layerCutEdgeEquivIdentity layer)
  apply congrArg Sum.inl
  exact Subtype.ext same

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Every recovered tagged port has exactly its physical piece's atom layer. -/
theorem layerCutTaggedPortEquiv_atomLayer
    (port : Equation588TaggedPort (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.layers.atomLayer (M.data.incidence.portAtom
      (layerCutTaggedPortEquiv parameters ell M representative port)) =
        layerCutSourcePhysicalLayer parameters ell M representative port.1 := by
  rw [← layerCutTaggedPortEquiv_atom, layerCutTaggedAtomEquiv_layer]
  rfl

/-- Same-piece ports with the same original edge have the same exact global
target, whether that local edge survives or is consumed at a boundary. -/
theorem layerCutGlobalPortEdge_eq_of_same_piece_originalEdge
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (piece : first.1 = second.1)
    (same : M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative second)) :
    equation588GlobalPortEdge first = equation588GlobalPortEdge second := by
  rcases first with ⟨firstIndex, first⟩
  rcases second with ⟨secondIndex, second⟩
  dsimp only at piece
  subst secondIndex
  apply equation588GlobalPortEdge_eq_of_taggedPortEdge_eq
  apply congrArg (Sigma.mk firstIndex)
  exact M.data.layerCutPortEdge_named_eq_of_eq M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative firstIndex) first second same

end Boltzmann.HardSphere
