module

public import Boltzmann.HardSphere.Equation588PiecewiseCandidateMoleculeIso
public import Boltzmann.HardSphere.Equation588PiecewiseRootLabels
public import Boltzmann.HardSphere.Equation588LabeledInterfaceCompatibility

/-!
# Full labeled candidate compatibility under actual compatible piece maps

Source: complete structure and root-label equivalence in Definitions 3.1
and 3.3, printed pages 25--26; exact terminal root fiber after the merge
(5.88), pages 57--58, of the locked arXiv:2408.07818v3 paper.

The actual full candidate MoleculeDataIso and the proved terminal-root
label law construct a LabeledMoleculeIso. BOTH complete inherited-label
kernels remain explicit to form the two labeled candidates. Piecewise
root-label isomorphisms and the actual forward interface square are separate
inputs. Physical-label piece maps prove that square through the registered
supported-label bridge, but do not discharge either full candidate kernel.
The physical-input result is still only a ROOT-label molecule isomorphism.

This constructs the displayed full labeled compatibility. It does not
derive interface compatibility from bare root-label source classes,
make a kernel universal, assert a forest or H0 equality, prove reverse
coverage or enumeration, or establish the full (5.88) sum identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
  LabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1)
variable (compatible : Equation588PiecewiseInterfaceCompatible source target
  (fun piece => (pieceIso piece).dataIso))
variable (sourceKernel : Equation588InheritedLabelKernelExact source)
variable (targetKernel : Equation588InheritedLabelKernelExact target)

/-- Full labeled compatibility uses the actual data isomorphism and keeps
both candidate label kernels visible. Interface compatibility is not
inferred from root-label piece isomorphisms alone. -/
def equation588CandidateLabeledMoleculeIsoOfPieceIso :
    LabeledMoleculeIso (equation588CandidateLabeledMolecule source sourceKernel)
      (equation588CandidateLabeledMolecule target targetKernel) where
  dataIso := equation588CandidateMoleculeDataIsoOfPieceIso
    source target (fun piece => (pieceIso piece).dataIso) compatible
  rootLabel_map line hroot := equation588Candidate_rootLabel_of_pieceIso
    source target pieceIso compatible sourceKernel targetKernel line hroot

/-- The bundled labeled map retains the exact independently constructed
molecule-data isomorphism. -/
@[simp] theorem equation588CandidateLabeledMoleculeIsoOfPieceIso_dataIso :
    (equation588CandidateLabeledMoleculeIsoOfPieceIso
      source target pieceIso compatible sourceKernel targetKernel).dataIso =
      equation588CandidateMoleculeDataIsoOfPieceIso source target
        (fun piece => (pieceIso piece).dataIso) compatible := rfl

/-- Physical-label piece maps prove the actual interface square. The
result remains a root-label molecule isomorphism, and both full kernels
are still required to form the compared labeled candidates. -/
def equation588CandidateLabeledMoleculeIsoOfPhysicalPieceIso
    (physicalIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PhysicalLabeledMoleculeIso (source.pieces piece).1 (target.pieces piece).1) :
    LabeledMoleculeIso (equation588CandidateLabeledMolecule source sourceKernel)
      (equation588CandidateLabeledMolecule target targetKernel) :=
  equation588CandidateLabeledMoleculeIsoOfPieceIso source target
    (fun piece => (physicalIso piece).toLabeledMoleculeIso)
    (equation588PhysicalPieceIso_interfaceCompatible source target physicalIso)
    sourceKernel targetKernel

end

end Boltzmann.HardSphere
