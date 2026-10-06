module

public import Boltzmann.HardSphere.Proposition72CutCodeCompatibility
public import Boltzmann.HardSphere.Proposition72RootLabelCoordinates
public import Boltzmann.HardSphere.Equation588TerminalRootLabelNaturality

/-!
# Actual code equality recovers the original root-labeled molecule class

The complete actual layer/root/link/matching code already recovers all
molecule data. Adding ONLY the terminal root-label graph supplies the exact
Definition-3.3 label law. The existing source-derived cut kernels and full
physical source reassembly are reused. Intermediate root labels and all
non-root labels remain unrecorded and are never assumed preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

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
variable (sameLinks : ∀ k,
  (proposition72CutCodeFiber parameters ell M representativeM codes sameM k).links =
    (proposition72CutCodeFiber parameters ell N representativeN codes sameN k).links)
variable (sameRoots : ∀ k,
  (proposition72CutCodeFiber parameters ell M representativeM codes sameM k).roots =
    (proposition72CutCodeFiber parameters ell N representativeN codes sameN k).roots)
variable {H : Finset ℕ}
variable (rootM : M.labels.rootLabelSet M.data.layers = H)
variable (rootN : N.labels.rootLabelSet N.data.layers = H)
variable (sameGraphs : ∀ (current next : PositiveCumulantLayerIndex ell.1)
  (adjacent : current.1 + 1 = next.1),
  proposition72CutCodeGraph parameters ell M representativeM codes sameM current next adjacent =
    proposition72CutCodeGraph parameters ell N representativeN codes sameN current next adjacent)
variable (sameTerminalLabels :
  (proposition72CutCodeFiber parameters ell M representativeM codes sameM
    (equation587TerminalPositiveLayer ell)).rootLabelGraph =
  (proposition72CutCodeFiber parameters ell N representativeN codes sameN
    (equation587TerminalPositiveLayer ell)).rootLabelGraph)

include sameTerminalLabels

/-- Equality of ONLY the actual terminal root-label coordinate proves the
terminal label law for the same full code-decoded piece isomorphism. -/
theorem proposition72CutCodePieceIso_terminalLabel
    (line : ((proposition72CutSequenceAtRoot parameters ell M representativeM rootM).pieces
      (equation587TerminalPositiveLayer ell)).1.data.incidence.Line)
    (root : ((proposition72CutSequenceAtRoot parameters ell M representativeM rootM).pieces
      (equation587TerminalPositiveLayer ell)).1.data.layers.IsRootLine line) :
    ((proposition72CutSequenceAtRoot parameters ell N representativeN rootN).pieces
      (equation587TerminalPositiveLayer ell)).1.labels
        ((proposition72CutCodePieceIso parameters ell M N representativeM representativeN
          codes sameM sameN sameLinks sameRoots rootM rootN
            (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
      ((proposition72CutSequenceAtRoot parameters ell M representativeM rootM).pieces
        (equation587TerminalPositiveLayer ell)).1.labels line :=
  Proposition72PresentationOfCode.lineMap_rootLabel
    (proposition72CutCodeFiber parameters ell M representativeM codes sameM
      (equation587TerminalPositiveLayer ell))
    (proposition72CutCodeFiber parameters ell N representativeN codes sameN
      (equation587TerminalPositiveLayer ell)) sameTerminalLabels line root

/-- The complete actual code recovers an ORIGINAL Definition-3.3 labeled
molecule isomorphism. The matching square, primitive/data maps, label law
and full source label kernels are all derived, never input conclusions. -/
def proposition72CutCodeOriginalLabeledIso : LabeledMoleculeIso M N :=
  (proposition72CutSequenceAtRoot_candidatePhysicalIso parameters ell M representativeM rootM).toLabeledMoleculeIso.symm.trans
    ((equation588CandidateLabeledIsoOfTerminalDataIso
      (proposition72CutSequenceAtRoot parameters ell M representativeM rootM)
      (proposition72CutSequenceAtRoot parameters ell N representativeN rootN)
      (proposition72CutCodePieceIso parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN)
      (proposition72CutCodeInterfaceCompatible parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN sameGraphs)
      (proposition72CutCodePieceIso_terminalLabel parameters ell M N representativeM representativeN
        codes sameM sameN sameLinks sameRoots rootM rootN sameTerminalLabels)
      (proposition72CutSequenceAtRoot_kernel parameters ell M representativeM rootM)
      (proposition72CutSequenceAtRoot_kernel parameters ell N representativeN rootN)).trans
      (proposition72CutSequenceAtRoot_candidatePhysicalIso parameters ell N representativeN rootN).toLabeledMoleculeIso)

include sameM sameN sameLinks sameRoots rootM rootN sameGraphs

/-- Equal complete actual codes give the SAME original root-labeled class,
with no quotient reconstruction or class-equality premise. -/
theorem proposition72CutCodeOriginalClass_eq :
    (Quotient.mk _ ⟨M, representativeM⟩ : ExactDefinition320F (parameters.fParameters ell)) =
      Quotient.mk _ ⟨N, representativeN⟩ :=
  Quotient.sound ⟨proposition72CutCodeOriginalLabeledIso parameters ell M N representativeM representativeN
    codes sameM sameN sameLinks sameRoots rootM rootN sameGraphs sameTerminalLabels⟩

end
end Boltzmann.HardSphere
