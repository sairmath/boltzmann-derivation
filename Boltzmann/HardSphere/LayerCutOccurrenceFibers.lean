module

public import Boltzmann.HardSphere.LayerCutPushoutRecovery
public import Boltzmann.HardSphere.Equation588EmptyRunCompressionBoundary

/-!
# Complete owner-occurrence fibers for actual temporal cuts

The full tagged-line equivalence restricts to each actual pushout owner
through the exact recovered original raw line. Both membership directions
follow from the actual pushout-line equivalence and its representative
law. No occurrence is discarded, including atom-free physical layers.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31, and the
literal same-line merge preceding (5.88), pages 57--58. This owner-fiber
equivalence assumes no extra owner, label-kernel, emptiness or edge-recovery
certificate, and makes no complete-incidence reassembly claim.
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
variable (owner : Equation588PushoutLine
  (layerCutExactRegularSequence parameters ell M representative))

/-- The entire actual owner fiber is exactly the original occurrences of
its recovered raw line, via the complete fixed-name tagged equivalence. -/
def layerCutOwnerOccurrenceEquiv :
    Equation588PushoutLineOccurrence
        (layerCutExactRegularSequence parameters ell M representative) owner ≃
      {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
        layerCutPushoutLineEquivOriginalLine parameters ell M representative owner} :=
  (layerCutTaggedLineEquivOccurrence parameters ell M representative).subtypeEquiv fun line => by
    rw [← layerCutPushoutLineEquivOriginalLine_mk]
    exact (layerCutPushoutLineEquivOriginalLine parameters ell M representative).injective.eq_iff.symm

/-- Restriction does not alter the complete tagged-line transport. -/
@[simp] theorem layerCutOwnerOccurrenceEquiv_val
    (occurrence : Equation588PushoutLineOccurrence
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    (layerCutOwnerOccurrenceEquiv parameters ell M representative owner occurrence).1 =
      layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1 := rfl

/-- The restricted inverse is the complete inverse tagged-line naming. -/
@[simp] theorem layerCutOwnerOccurrenceEquiv_symm_val
    (occurrence : {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative owner}) :
    ((layerCutOwnerOccurrenceEquiv parameters ell M representative owner).symm occurrence).1 =
      (layerCutTaggedLineEquivOccurrence parameters ell M representative).symm occurrence.1 := rfl

/-- Every occurrence keeps its actual absolute physical-layer index. -/
@[simp] theorem layerCutOwnerOccurrenceEquiv_layer
    (occurrence : Equation588PushoutLineOccurrence
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    (layerCutOwnerOccurrenceEquiv parameters ell M representative owner occurrence).1.1.1 =
      occurrence.1.1.1 := rfl

/-- The fixed occurrence decoder has exactly the owner's recovered raw line. -/
theorem layerCutOwnerOccurrenceEquiv_rawLine
    (occurrence : Equation588PushoutLineOccurrence
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    (layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1).2.1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative owner :=
  (layerCutOwnerOccurrenceEquiv parameters ell M representative owner occurrence).2

/-- The inverse also retains the same absolute physical layer. -/
@[simp] theorem layerCutOwnerOccurrenceEquiv_symm_layer
    (occurrence : {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative owner}) :
    ((layerCutOwnerOccurrenceEquiv parameters ell M representative owner).symm occurrence).1.1.1 =
      occurrence.1.1.1 := by
  have same := congrArg (fun value : M.data.LayerOccurrence => value.1.1)
    ((layerCutTaggedLineEquivOccurrence parameters ell M representative).apply_symm_apply occurrence.1)
  exact same

end

end Boltzmann.HardSphere
