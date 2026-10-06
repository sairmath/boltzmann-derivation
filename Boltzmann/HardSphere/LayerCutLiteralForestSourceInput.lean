module

public import Boltzmann.HardSphere.LayerCutCanonicalInitialForest
public import Boltzmann.HardSphere.LayerCutCandidateIsomorphism

/-!
# The actual literal-forest source input reconstructs its original root fiber

The source-exact original molecule determines its actual cut sequence,
the complete canonical initial forest on literal H0, the full forest
realization, the inherited-label kernel, and the terminal cap. These are
the genuine inputs of the existing literal-forest forward constructor.
The resulting root-fiber element equals the original supplied class by
the actual complete reassembly isomorphism, not by a desired inverse premise.

Source: the full-support forest after (5.71), printed page 54, and the
same L in (5.87)--(5.88), printed pages 57--58. This proves a source input
and its reconstruction for every SUPPLIED original exact representative.
It does not prove arbitrary source-sequence injectivity, coarse piece-class
descent, existence of an original representative, or the full sum identity.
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

/-- The full literal source-forest constructor has no additional forest,
realization, kernel, cap or qualifying-target hypothesis for actual cuts. -/
def layerCutLiteralForestSourceExactFRootFiber :
    Proposition325SourceExactFRootFiber parameters ell
      (M.labels.rootLabelSet M.data.layers) :=
  equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
    (layerCutExactRegularSequence parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)
    (layerCutSource_terminalRootCap parameters ell M representative)
    (layerCutCanonicalInitialForestRealization parameters ell M representative).1
    (layerCutCanonicalInitialForestRealization parameters ell M representative).2

/-- The literal initial-forest source input reconstructs the original class
in its EXACT fixed-root fiber, retaining every root label and all structure. -/
theorem layerCutLiteralForestSourceExactFRootFiber_eq_original :
    layerCutLiteralForestSourceExactFRootFiber parameters ell M representative =
      ExactDefinition320FRootFiber.mk M representative := by
  apply Subtype.ext
  change (layerCutCandidateSourceExactFRootFiber parameters ell M representative).1 = _
  exact layerCutCandidateSourceExactFRootFiber_class parameters ell M representative

end
end Boltzmann.HardSphere
