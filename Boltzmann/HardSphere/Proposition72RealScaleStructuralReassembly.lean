module

public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps
public import Boltzmann.HardSphere.LayerCutCandidateIsomorphism

/-!
# Existing complete cut/reassembly applied to the original real source

The proved common auxiliary-cap adapter supplies every membership clause
needed by the existing structural theorem. The pieces are still the same
original actual temporal cuts, and the complete candidate molecule and ALL
particle labels recover the original source. No global carrier reconstruction
is duplicated and no isomorphism is assumed.

The auxiliary epsilon and caps serve only to call the structural API. All
quantitative Proposition 7.2 bounds must continue using the original real
scales, original molecule size and original rho.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.Section10
noncomputable section

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleRegularFClauses scales Gamma ell M)

private abbrev auxiliary := proposition72AuxiliaryStructuralCaps scales Gamma ell

/-- The unchanged actual cuts of an original real-source representative,
qualified by the one common constructed auxiliary structural parameter. -/
def proposition72RealScaleCutSequence :
    Equation587ExactRegularRepresentativeSequence
      (auxiliary (scales := scales) (Gamma := Gamma) (ell := ell)).parameters
      (auxiliary (scales := scales) (Gamma := Gamma) (ell := ell)).layer
      (M.labels.rootLabelSet M.data.layers) :=
  layerCutExactRegularSequence _ _ M (source.toAuxiliaryExactRepresentative (auxiliary))

/-- Every piece remains the same actual original temporal cut. The cap
adapter changes neither its raw identities nor its root/link carriers. -/
theorem proposition72RealScaleCutSequence_piece
    (k : PositiveCumulantLayerIndex (auxiliary (scales := scales) (Gamma := Gamma) (ell := ell)).layer.1) :
    ((proposition72RealScaleCutSequence source).pieces k).1 =
      M.layerCut (layerCutSourcePhysicalLayer _ _ M
        (source.toAuxiliaryExactRepresentative (auxiliary)) k) := rfl

/-- The existing structural reassembly now yields full molecule-data
recovery for the original REAL-source representative, without a target
isomorphism premise or a new global line/edge quotient construction. -/
def proposition72RealScaleCutCandidateMoleculeIso :
    MoleculeDataIso (equation588CandidateMoleculeData (proposition72RealScaleCutSequence source))
      M.data :=
  layerCutCandidateMoleculeDataIso _ _ M (source.toAuxiliaryExactRepresentative (auxiliary))

/-- The source-derived complete label kernel and existing physical-label
reassembly recover every original particle label on the same full molecule. -/
def proposition72RealScaleCutCandidatePhysicalIso :
    PhysicalLabeledMoleculeIso
      (equation588CandidateLabeledMolecule (proposition72RealScaleCutSequence source)
        (layerCutExactRegularSequence_inheritedLabelKernelExact _ _ M
          (source.toAuxiliaryExactRepresentative (auxiliary)))) M :=
  layerCutCandidatePhysicalLabeledMoleculeIso _ _ M
    (source.toAuxiliaryExactRepresentative (auxiliary))

end
end Boltzmann.HardSphere
