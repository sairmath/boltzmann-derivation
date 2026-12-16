module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateStructure
public import Boltzmann.HardSphere.Equation588CandidateCSkeletonEquiv
public import Boltzmann.HardSphere.Equation588CandidateClauseB
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Actual layer bond forests of the native equation-(5.88) candidate

For a C-molecule the existing C-skeleton bond equivalence restricts to
exactly the raw bonds with both endpoints in the selected layer. The
resulting graph isomorphism preserves original atoms and bond identities.
Composing it with the native candidate layer C-skeleton isomorphism
transports the original piece forests to every candidate atom layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

private theorem layer_bond_endpoints
    (data : MoleculeData) (h : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer data.layers.bounds) (bond : data.LayerCSkeletonBond h layer) :
    orientation.parentAtom (hC.cSkeletonBondEquivBondEdge h.linePathWellFormed bond.1) =
        (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1 ∧
      orientation.childAtom (hC.cSkeletonBondEquivBondEdge h.linePathWellFormed bond.1) =
        (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1 := by
  have hlower := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (data.layerCSkeletonBondLowerCAtom_mem h layer bond)
  have hupper := (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (data.layerCSkeletonBondUpperCAtom_mem h layer bond)
  rw [hC.orientedCSkeletonEdge_firstEdge h.linePathWellFormed] at hlower
  rw [hC.orientedCSkeletonEdge_lastEdge h.linePathWellFormed] at hupper
  have hends := orientation.parentVia_endpoints
    (hC.cSkeletonBondEquivBondEdge h.linePathWellFormed bond.1)
  exact ⟨h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.1 hupper,
    h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.2 hlower⟩

private theorem layer_bond_iff
    (data : MoleculeData) (h : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer data.layers.bounds)
    (bond : data.incidence.CSkeletonBond h.linePathWellFormed) :
    data.IsLayerCSkeletonBond h layer bond ↔
      hC.cSkeletonBondEquivBondEdge h.linePathWellFormed bond ∈
        data.incidence.bondsWithin orientation (data.layers.atomsAt layer) := by
  rw [data.incidence.mem_bondsWithin]
  constructor
  · intro hbond
    have hends := layer_bond_endpoints data h hC orientation layer ⟨bond, hbond⟩
    rw [hends.1, hends.2]
    exact ⟨(data.layers.mem_atomsAt layer _).mpr
        (data.layerCSkeletonBondUpperEndpoint h layer ⟨bond, hbond⟩).2,
      (data.layers.mem_atomsAt layer _).mpr
        (data.layerCSkeletonBondLowerEndpoint h layer ⟨bond, hbond⟩).2⟩
  · rintro ⟨hparent, hchild⟩
    have hends := orientation.parentVia_endpoints
      (hC.cSkeletonBondEquivBondEdge h.linePathWellFormed bond)
    constructor
    · intro atom hatom
      rw [data.incidence.mem_cSkeletonEndpoints] at hatom
      rw [hC.orientedCSkeletonEdge_firstEdge h.linePathWellFormed,
        hC.orientedCSkeletonEdge_lastEdge h.linePathWellFormed] at hatom
      rcases hatom with hlower | hupper
      · have heq := h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.2 hlower
        exact (data.layers.mem_atomsAt layer atom.1).mp (heq ▸ hchild)
      · have heq := h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.1 hupper
        exact (data.layers.mem_atomsAt layer atom.1).mp (heq ▸ hparent)
    · unfold SameLayerOvSegment
      rw [hC.orientedCSkeletonEdge_firstEdge h.linePathWellFormed,
        hC.orientedCSkeletonEdge_lastEdge h.linePathWellFormed]
      exact Relation.EqvGen.refl _

/-- The native layer C-skeleton and the original induced bond multigraph
are isomorphic for a C-molecule. The edge map restricts the existing
singleton-segment/raw-bond equivalence, rather than identifying equal counts. -/
def toy_layerCSkeleton_inducedBondMultigraphIso
    (data : MoleculeData) (h : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraphIso (data.layerCSkeletonMultigraph h layer)
      (data.incidence.inducedBondMultigraph orientation (data.layers.atomsAt layer)) := by
  let vertices : data.LayerCAtom layer ≃ data.incidence.AtomIn (data.layers.atomsAt layer) := {
    toFun := fun atom => ⟨atom.1.1, (data.layers.mem_atomsAt layer _).mpr atom.2⟩
    invFun := fun atom => ⟨⟨atom.1, hC atom.1⟩, (data.layers.mem_atomsAt layer _).mp atom.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let edges : data.LayerCSkeletonBond h layer ≃
      data.incidence.BondIn orientation (data.layers.atomsAt layer) :=
    (hC.cSkeletonBondEquivBondEdge h.linePathWellFormed).subtypeEquiv
      (layer_bond_iff data h hC orientation layer)
  refine ⟨vertices, edges, ?_⟩
  intro bond
  change Sym2.mk _ _ = Sym2.map vertices (Sym2.mk _ _)
  rw [Sym2.map_mk]
  apply Sym2.eq_iff.mpr
  right
  constructor
  · exact Subtype.ext (layer_bond_endpoints data h hC orientation layer bond).1
  · exact Subtype.ext (layer_bond_endpoints data h hC orientation layer bond).2

end

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual candidate layer corresponding to one original source piece
is a bond forest whenever that piece's complete original bond graph is a
forest. All C-atoms, including isolated atoms, retain their layer identities. -/
theorem toy_equation588Candidate_layer_forest_atPiece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hC : ∀ piece, (sequence.pieces piece).1.data.incidence.IsCMolecule)
    (piece : PositiveCumulantLayerIndex ell.1)
    (sourceOrientation : (sequence.pieces piece).1.data.incidence.BondOrientationWellFormed)
    (hforest : ((sequence.pieces piece).1.data.incidence.inducedBondMultigraph
      sourceOrientation (sequence.pieces piece).1.data.incidence.atomFinset).IsForest)
    (orientation : (equation588CandidateRawIncidence sequence).BondOrientationWellFormed) :
    ((equation588CandidateRawIncidence sequence).inducedBondMultigraph orientation
      ((equation588CandidateMoleculeData sequence).layers.atomsAt
        (equation588CandidatePieceLayer (ell := ell) piece))).IsForest := by
  apply ((equation588CandidateMoleculeData sequence).toy_layerCSkeleton_inducedBondMultigraphIso
    (equation588CandidateMoleculeData_wellFormed sequence)
    (toy_equation588Candidate_isCMolecule sequence hC) orientation _).isForest_iff.mp
  apply (equation588LayerCSkeletonMultigraphIso sequence piece).isForest_iff.mp
  apply ((sequence.pieces piece).1.data.toy_layerCSkeleton_inducedBondMultigraphIso
    (sequence.pieces piece).1.wellFormed (hC piece) sourceOrientation _).isForest_iff.mpr
  rwa [definition57320_atomsAt_top_eq_atomFinset (equation588Piece_singleLayerAt sequence piece)]

/-- Whole-atom forests of all original C-pieces supply every actual
candidate layer forest. The native piece/layer equivalence selects its
source; no total-rank identity is used to infer an individual layer fact. -/
theorem toy_equation588Candidate_layer_forest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hC : ∀ piece, (sequence.pieces piece).1.data.incidence.IsCMolecule)
    (sourceOrientation : ∀ piece, (sequence.pieces piece).1.data.incidence.BondOrientationWellFormed)
    (hforest : ∀ piece, ((sequence.pieces piece).1.data.incidence.inducedBondMultigraph
      (sourceOrientation piece) (sequence.pieces piece).1.data.incidence.atomFinset).IsForest)
    (orientation : (equation588CandidateRawIncidence sequence).BondOrientationWellFormed)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    ((equation588CandidateRawIncidence sequence).inducedBondMultigraph orientation
      ((equation588CandidateMoleculeData sequence).layers.atomsAt layer)).IsForest := by
  obtain ⟨piece, rfl⟩ :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).surjective layer
  exact toy_equation588Candidate_layer_forest_atPiece sequence hC piece
    (sourceOrientation piece) (hforest piece) orientation

end

end Boltzmann.HardSphere
