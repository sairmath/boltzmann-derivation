module

public import Boltzmann.Molecule.Cutting.ToyCutOutputFreeCarriers
public import Boltzmann.Molecule.Cutting.ToyCutReaderReline
public import Boltzmann.Molecule.Cutting.ToyGoodnessCarriers

/-!
# Elementary shapes and goodness on the actual free output

The concrete free-output atom and port equivalences and edge embedding
satisfy the proved relining interface. This transports the existing cut
forms, degree, elementary and thirty-three predicates without changing
those concepts. Definition 9.4 uses precisely the image of the supplied
actual output-reader support. Extra empty-edge coordinates are retained in
the output; they are simply not read by an atomic port.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (A : Finset M.Atom)
  (layers : LayerData (M.toyCutRaw A).toyCutReline)
  (links : InitialLinkData (M.toyCutRaw A).toyCutReline)
  (hcut : (⟨(M.toyCutRaw A).toyCutReline, layers, links⟩ : MoleculeData).WellFormed)

private abbrev output : MoleculeData := M.toyCutOutputData A layers links hcut true
private abbrev atoms := M.toyCutOutputFreeAtomEquiv A layers links hcut
private abbrev ports := M.toyCutOutputFreePortEquiv A layers links hcut
private abbrev edges := M.toyCutOutputFreeEdgeEmbedding A layers links hcut

/-- Current piece forms agree at every actual corresponding port. -/
theorem toyCutOutputFree_piecePortForm (hC : M.IsCMolecule)
    (S T : Finset (M.toyFreePiece A).Atom) (p : (M.toyFreePiece A).Port) :
    (output M A layers links hcut).incidence.piecePortForm
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding)
      (ports M A layers links hcut p) = (M.toyFreePiece A).piecePortForm S T p :=
  toyReline_piecePortForm (atoms M A layers links hcut) (ports M A layers links hcut)
    (edges M A layers links hcut) (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC) S T p

/-- Fixed-port degrees agree on the exact mapped current state and piece. -/
theorem toyCutOutputFree_pieceDegree (hC : M.IsCMolecule)
    (S T : Finset (M.toyFreePiece A).Atom) (a : (M.toyFreePiece A).Atom) :
    (output M A layers links hcut).incidence.pieceDegree
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding)
      (atoms M A layers links hcut a) = (M.toyFreePiece A).pieceDegree S T a :=
  toyReline_pieceDegree (atoms M A layers links hcut) (ports M A layers links hcut)
    (edges M A layers links hcut) (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC) S T a

/-- All original elementary alternatives transport to the actual free output. -/
theorem toyCutOutputFree_elementary (hC : M.IsCMolecule)
    (S T : Finset (M.toyFreePiece A).Atom) :
    (output M A layers links hcut).incidence.PieceIsElementary
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding) ↔
        (M.toyFreePiece A).PieceIsElementary S T :=
  toyReline_pieceIsElementary (atoms M A layers links hcut) (ports M A layers links hcut)
    (edges M A layers links hcut) (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC) S T

/-- The original thirty-three shape transports on the same current state. -/
theorem toyCutOutputFree_thirtyThree (hC : M.IsCMolecule)
    (S T : Finset (M.toyFreePiece A).Atom) :
    (output M A layers links hcut).incidence.PieceIsThirtyThree
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding) ↔
        (M.toyFreePiece A).PieceIsThirtyThree S T :=
  toyReline_pieceIsThirtyThree (atoms M A layers links hcut) (ports M A layers links hcut)
    (edges M A layers links hcut) (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC) S T

/-- Native component restriction retains the supplied whole-cut atom-layer reading. -/
theorem toyCutOutputFree_atomLayer (a : (M.toyFreePiece A).Atom) :
    (output M A layers links hcut).layers.atomLayer
      (atoms M A layers links hcut a) =
        layers.atomLayer (M.toyFreeAtomEquiv A a).1 := by
  change layers.atomLayer
    (M.toyCutOutputAtomEquiv A layers links hcut true
      (M.toyCutOutputFreeAtomEquiv A layers links hcut a)).1 = _
  rw [M.toyCutOutputFreeAtomEquiv_decode]

variable (originalLayers : LayerData M)
  (hLayer : ∀ a : M.Atom,
    (layers.atomLayer a).1 = (originalLayers.atomLayer a).1)

include hLayer in
/-- Definition 9.4 keeps its fixed witnesses over the entire actual support image. -/
theorem toyCutOutputFree_goodThirtyThree (hC : M.IsCMolecule) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d
      (output M A layers links hcut).incidence)) (S T : Finset (M.toyFreePiece A).Atom) :
    (output M A layers links hcut).incidence.ToyGoodThirtyThree
      (output M A layers links hcut).layers d epsilon support
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding) ↔
    (M.toyFreePiece A).ToyGoodThirtyThree (M.toyFreeLayerReaders originalLayers A)
      d epsilon (toyRelineAssociatedReader (atoms M A layers links hcut)
        (edges M A layers links hcut) d '' support) S T := by
  apply toyReline_goodThirtyThree (atoms M A layers links hcut)
    (ports M A layers links hcut) (edges M A layers links hcut)
    (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC)
  intro a
  rw [M.toyCutOutputFree_atomLayer]
  exact hLayer _

include hLayer in
/-- Universal goodness is equivalent on the actual output and its exact reader image. -/
theorem toyCutOutputFree_allThirtyThreeGood (hC : M.IsCMolecule) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d
      (output M A layers links hcut).incidence)) :
    (output M A layers links hcut).incidence.ToyAllThirtyThreeGood
      (output M A layers links hcut).layers d epsilon support ↔
    (M.toyFreePiece A).ToyAllThirtyThreeGood (M.toyFreeLayerReaders originalLayers A)
      d epsilon (toyRelineAssociatedReader (atoms M A layers links hcut)
        (edges M A layers links hcut) d '' support) := by
  apply toyReline_allThirtyThreeGood (atoms M A layers links hcut)
    (ports M A layers links hcut) (edges M A layers links hcut)
    (M.toyFreePiece_isCMolecule hC A)
    (M.toyCutOutputFree_isCMolecule A layers links hcut hC)
    (M.toyCutOutputFree_portAtom A layers links hcut)
    (M.toyCutOutputFree_portSide A layers links hcut)
    (M.toyCutOutputFree_portEdge A layers links hcut)
    (M.toyCutOutputFree_edgeForm A layers links hcut hC)
  intro a
  rw [M.toyCutOutputFree_atomLayer]
  exact hLayer _

end

end Boltzmann.Molecule.RawIncidence
