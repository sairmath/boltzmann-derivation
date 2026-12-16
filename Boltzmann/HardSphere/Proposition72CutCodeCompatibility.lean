module

public import Boltzmann.HardSphere.Proposition72CutSequenceAtRoot
public import Boltzmann.HardSphere.Proposition72ActualMatchingInterface
public import Boltzmann.HardSphere.Proposition72FixedCodeMoleculeIso
public import Boltzmann.HardSphere.Equation588PiecewiseCandidateMoleculeIso

/-!
# Actual common cut codes imply the existing full interface compatibility

The actual cut presentations occupy their counted incidence-code fibers.
Equal root/link coordinates construct every full piece isomorphism. Equal
complete matching-graph coordinates then prove the precise existing
Equation588PiecewiseInterfaceCompatible square, through the proved identity
of the counted matching and the source-derived original interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- An original actual cut in its fixed common counted incidence-code fiber. -/
def proposition72CutCodeFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
    (same : ∀ k, proposition72ActualCutIncidenceCode M
      (layerCutSourcePhysicalLayer parameters ell M representative k) = (codes k).1)
    (k : PositiveCumulantLayerIndex ell.1) : Proposition72PresentationOfCode (codes k) :=
  ⟨proposition72ActualCutPresentation M
    (layerCutSourcePhysicalLayer parameters ell M representative k), same k⟩

/-- All original actual adjacent matching pairs in the two fixed common
incidence-code line carriers; no interface equation is a premise. -/
def proposition72CutCodeGraph (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
    (same : ∀ k, proposition72ActualCutIncidenceCode M
      (layerCutSourcePhysicalLayer parameters ell M representative k) = (codes k).1)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1) :
    Finset ((codes current).Line × (codes next).Line) :=
  proposition72MatchingGraph (proposition72ActualAdjacentLayerMatching M.data
    (layerCutSourcePhysicalLayer parameters ell M representative current)
    (layerCutSourcePhysicalLayer parameters ell M representative next) adjacent)
    (proposition72CutCodeFiber parameters ell M representative codes same current).lines
    (proposition72CutCodeFiber parameters ell M representative codes same next).lines

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M N : LabeledMolecule)
variable (representativeM : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (representativeN : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) N)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (sameM : ∀ k, proposition72ActualCutIncidenceCode M
  (layerCutSourcePhysicalLayer parameters ell M representativeM k) = (codes k).1)
variable (sameN : ∀ k, proposition72ActualCutIncidenceCode N
  (layerCutSourcePhysicalLayer parameters ell N representativeN k) = (codes k).1)

private abbrev sourcePiece (k : PositiveCumulantLayerIndex ell.1) :=
  proposition72CutCodeFiber parameters ell M representativeM codes sameM k
private abbrev targetPiece (k : PositiveCumulantLayerIndex ell.1) :=
  proposition72CutCodeFiber parameters ell N representativeN codes sameN k

variable (sameLinks : ∀ k,
  (sourcePiece parameters ell M representativeM codes sameM k).links =
    (targetPiece parameters ell N representativeN codes sameN k).links)
variable (sameRoots : ∀ k,
  (sourcePiece parameters ell M representativeM codes sameM k).roots =
    (targetPiece parameters ell N representativeN codes sameN k).roots)
variable {H : Finset ℕ}
variable (rootM : M.labels.rootLabelSet M.data.layers = H)
variable (rootN : N.labels.rootLabelSet N.data.layers = H)

/-- Full stored piece isomorphisms are DECODED from equal actual code
coordinates. Both absolute singleton bounds are the original piece index. -/
def proposition72CutCodePieceIso (k : PositiveCumulantLayerIndex ell.1) :
    MoleculeDataIso
      ((proposition72CutSequenceAtRoot parameters ell M representativeM rootM).pieces k).1.data
      ((proposition72CutSequenceAtRoot parameters ell N representativeN rootN).pieces k).1.data :=
  Proposition72PresentationOfCode.moleculeIso
    (sourcePiece parameters ell M representativeM codes sameM k)
    (targetPiece parameters ell N representativeN codes sameN k)
    (sameLinks k) (sameRoots k) rfl rfl

/-- Equality of the complete actual matching graph constructs the exact
forward interface square required by the existing whole reassembly. -/
theorem proposition72CutCodeInterfaceCompatible
    (sameGraphs : ∀ (current next : PositiveCumulantLayerIndex ell.1)
      (adjacent : current.1 + 1 = next.1),
      proposition72CutCodeGraph parameters ell M representativeM codes sameM current next adjacent =
        proposition72CutCodeGraph parameters ell N representativeN codes sameN current next adjacent) :
    Equation588PiecewiseInterfaceCompatible
      (proposition72CutSequenceAtRoot parameters ell M representativeM rootM)
      (proposition72CutSequenceAtRoot parameters ell N representativeN rootN)
      (proposition72CutCodePieceIso parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN) := by
  intro current next adjacent line
  let pieceIso := proposition72CutCodePieceIso parameters ell M N representativeM representativeN
    codes sameM sameN sameLinks sameRoots rootM rootN
  let targetRoot := (pieceIso current).rootLineEquiv line
  let sourceInput := proposition72ActualInterfaceMatchingInput parameters ell M representativeM
    current next adjacent line
  let targetInput := proposition72ActualInterfaceMatchingInput parameters ell N representativeN
    current next adjacent targetRoot
  have inputs :
      (sourcePiece parameters ell M representativeM codes sameM current).lines sourceInput.1 =
        (targetPiece parameters ell N representativeN codes sameN current).lines targetInput.1 := by
    exact ((targetPiece parameters ell N representativeN codes sameN current).lines.apply_symm_apply
      ((sourcePiece parameters ell M representativeM codes sameM current).lines line.1)).symm
  have square := proposition72MatchingGraph_square_of_eq
    (proposition72ActualAdjacentLayerMatching M.data
      (layerCutSourcePhysicalLayer parameters ell M representativeM current)
      (layerCutSourcePhysicalLayer parameters ell M representativeM next) adjacent)
    (proposition72ActualAdjacentLayerMatching N.data
      (layerCutSourcePhysicalLayer parameters ell N representativeN current)
      (layerCutSourcePhysicalLayer parameters ell N representativeN next) adjacent)
    (sourcePiece parameters ell M representativeM codes sameM current).lines
    (sourcePiece parameters ell M representativeM codes sameM next).lines
    (targetPiece parameters ell N representativeN codes sameN current).lines
    (targetPiece parameters ell N representativeN codes sameN next).lines
    (sameGraphs current next adjacent) sourceInput targetInput inputs
  rw [proposition72ActualMatching_eq_interface, proposition72ActualMatching_eq_interface] at square
  apply (targetPiece parameters ell N representativeN codes sameN next).lines.injective
  change (targetPiece parameters ell N representativeN codes sameN next).lines
      ((targetPiece parameters ell N representativeN codes sameN next).lines.symm
        ((sourcePiece parameters ell M representativeM codes sameM next).lines _)) = _
  rw [Equiv.apply_symm_apply]
  exact square

/-- Existing complete global reassembly applied to the DECODED piece maps
and the PROVED actual matching square gives full original molecule data
recovery from equal common layer/root/link/matching coordinates. -/
def proposition72CutCodeOriginalMoleculeIso
    (sameGraphs : ∀ (current next : PositiveCumulantLayerIndex ell.1)
      (adjacent : current.1 + 1 = next.1),
      proposition72CutCodeGraph parameters ell M representativeM codes sameM current next adjacent =
        proposition72CutCodeGraph parameters ell N representativeN codes sameN current next adjacent) :
    MoleculeDataIso M.data N.data :=
  (proposition72CutSequenceAtRoot_candidateIso parameters ell M representativeM rootM).symm.trans
    ((equation588CandidateMoleculeDataIsoOfPieceIso
      (proposition72CutSequenceAtRoot parameters ell M representativeM rootM)
      (proposition72CutSequenceAtRoot parameters ell N representativeN rootN)
      (proposition72CutCodePieceIso parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN)
      (proposition72CutCodeInterfaceCompatible parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN sameGraphs)).trans
      (proposition72CutSequenceAtRoot_candidateIso parameters ell N representativeN rootN))

end
end Boltzmann.HardSphere
