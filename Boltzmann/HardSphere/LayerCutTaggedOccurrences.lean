module

public import Boltzmann.HardSphere.LayerCutRegularSequence
public import Boltzmann.HardSphere.Equation588TaggedLinePushout
public import Boltzmann.Molecule.LayerOccurrenceQuotient

/-!
# Actual cut-sequence tagged lines are the original layer occurrences

The piece index is transported by the complete physical-layer equivalence,
and each actual cut line is decoded by its fixed complete occurring-line
naming. This is an equivalence of the actual dependent carriers, including
atom-free lines. Literal labels commute with the original raw-line owner.
No interface relation, quotient identification, kernel or reassembly is
assumed or concluded by this carrier equivalence alone.

Source: Definitions 3.1 and 3.18, pages 25--26 and 31, and the actual
layer merge in (5.87)--(5.88), pages 57--58, of locked arXiv:2408.07818v3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Every actual tagged line of the source-derived cut sequence is exactly
one original physical-layer occurrence, through fixed finite line decoding. -/
def layerCutTaggedLineEquivOccurrence (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    Equation588TaggedLine (layerCutExactRegularSequence parameters ell M representative) ≃
      M.data.LayerOccurrence :=
  Equiv.sigmaCongr (layerCutPhysicalLayerEquiv parameters ell M representative)
    fun k => (M.data.layerCutLineEquivIdentity
      (layerCutSourcePhysicalLayer parameters ell M representative k)).symm

/-- Forward transport retains both the actual physical layer and the
complete original occurring-line decoder of that actual cut. -/
@[simp] theorem layerCutTaggedLineEquivOccurrence_mk
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : ((layerCutExactRegularSequence parameters ell M representative).pieces k).1.data.incidence.Line) :
    layerCutTaggedLineEquivOccurrence parameters ell M representative ⟨k, line⟩ =
      ⟨layerCutSourcePhysicalLayer parameters ell M representative k,
        (M.data.layerCutLineEquivIdentity
          (layerCutSourcePhysicalLayer parameters ell M representative k)).symm line⟩ := rfl

/-- The inverse names the same original occurrence in the same actual piece. -/
@[simp] theorem layerCutTaggedLineEquivOccurrence_symm_mk
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : M.data.ExactLayerLine
      (layerCutSourcePhysicalLayer parameters ell M representative k)) :
    (layerCutTaggedLineEquivOccurrence parameters ell M representative).symm
        ⟨layerCutSourcePhysicalLayer parameters ell M representative k, line⟩ =
      ⟨k, M.data.layerCutLineEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k) line⟩ := by
  apply (layerCutTaggedLineEquivOccurrence parameters ell M representative).injective
  rw [Equiv.apply_symm_apply, layerCutTaggedLineEquivOccurrence_mk,
    Equiv.symm_apply_apply]

/-- The actual physical layer index remains exactly the original piece index. -/
@[simp] theorem layerCutTaggedLineEquivOccurrence_layer
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (line : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutTaggedLineEquivOccurrence parameters ell M representative line).1.1 =
      line.1.1 := rfl

/-- The occurrence's raw owner is the actual original line, not its label
or an arbitrarily chosen finite enumeration coordinate. -/
@[simp] theorem layerCutTaggedLineEquivOccurrence_rawLine
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (line : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutTaggedLineEquivOccurrence parameters ell M representative line).2.1 =
      ((M.data.layerCutLineEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative line.1)).symm line.2).1 := rfl

/-- Literal inherited labels are the original physical label of the
decoded actual raw owner at every occurrence. -/
theorem layerCutTaggedLineEquivOccurrence_label
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (line : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    equation588TaggedLineLabel
        (layerCutExactRegularSequence parameters ell M representative) line =
      M.labels (layerCutTaggedLineEquivOccurrence parameters ell M representative line).2.1 := rfl

end

end Boltzmann.HardSphere
