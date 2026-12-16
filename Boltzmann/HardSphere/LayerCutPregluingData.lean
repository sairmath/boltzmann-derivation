module

public import Boltzmann.HardSphere.LayerCutRegularSequence
public import Boltzmann.Molecule.LayerCutInitialLinkLabels

/-!
# The actual cut sequence has the exact initial-link pregluing boundary

The first actual piece is the original bottom cut, so its complete
initial-link label support is exactly the original H_0. Combining this
proved identity with the already constructed coherent sequence supplies
every field of the equation-(5.88) pregluing input, without assuming a
sequence or its initial boundary. Source: (5.87)--(5.88), printed pages
57--58, with Definition 3.20(1d) and Definition 5.14. Reassembly, inverse
isomorphism, source-class descent and the equation itself remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Every supplied source-exact regular representative gives actual
pregluing data: fully qualifying cuts, root descent, its literal terminal
root set, and the complete original first-piece initial-link support. -/
def layerCutExactRegularPregluingData :
    Equation588ExactRegularPregluingData parameters ell
      (M.labels.rootLabelSet M.data.layers) where
  toEquation587ExactRegularRepresentativeSequence :=
    layerCutExactRegularSequence parameters ell M representative
  firstInitialLinkLabelSet_eq := by
    change initialLinkLabelSet
        (M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative
          (equation588FirstPositiveLayer ell))) =
      layerCutRootFamily parameters ell M representative (equation588ZeroRootIndex ell)
    rw [layerCutSourcePhysicalLayer_first, layerCut_initialLinkLabelSet_bottom,
      layerCutRootFamily_zero]

/-- Adding the exact initial boundary does not change the actual sequence. -/
@[simp] theorem layerCutExactRegularPregluingData_toSequence :
    (layerCutExactRegularPregluingData parameters ell M representative).toEquation587ExactRegularRepresentativeSequence =
      layerCutExactRegularSequence parameters ell M representative := rfl

/-- The actual first piece is precisely the original bottom cut. -/
@[simp] theorem layerCutExactRegularPregluingData_firstPiece :
    (layerCutExactRegularPregluingData parameters ell M representative).firstPiece =
      M.layerCut M.data.layers.bounds.bottom := by
  change M.layerCut (layerCutSourcePhysicalLayer parameters ell M representative
      (equation588FirstPositiveLayer ell)) = _
  rw [layerCutSourcePhysicalLayer_first]

end

end Boltzmann.HardSphere
