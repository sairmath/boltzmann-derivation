module

public import Boltzmann.HardSphere.LayerCutTaggedOccurrences
public import Boltzmann.HardSphere.Equation588AtomFreeRunBoundary
public import Boltzmann.HardSphere.Equation588EmptyRunCompressionBoundary

/-!
# Actual empty cut occurrences and original layer atom incidence

The fixed complete atom map identifies actual atom-bearing lines with
genuine original incidence in the selected physical layer. The actual
line-path certificate then identifies the empty bottom-end form, without
any aggregate atom-count argument. The occurrence version keeps the
literal source physical layer and raw-line owner.

Source: Definitions 3.1 and 3.18--3.20, printed pages 25--27 and 31--32,
and the empty-run compression preceding (5.88), pages 57--58. This is the
exact emptiness boundary needed to recover original compression edges;
no shared-edge identity, edge equivalence or reassembly is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- An actual cut line carries an atom exactly when the original line
really intersects the selected layer's full original atom set. -/
theorem layerCut_atomBearing_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.ExactLayerLine layer) :
    (∃ atom : (M.layerCut layer).data.incidence.Atom,
      (M.layerCut layer).data.incidence.AtomOnLine atom
        (M.data.layerCutLineEquivIdentity layer line)) ↔
      M.data.incidence.LineIntersectsAtomSet (M.data.layers.atomsAt layer) line.1 := by
  constructor
  · rintro ⟨atom, onLine⟩
    obtain ⟨original, rfl⟩ := (M.data.layerCutAtomEquivIdentity layer).surjective atom
    exact ⟨original.1, original.2,
      (M.data.layerCutRawIncidence_atomOnLine_naming_iff M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) original line).mp onLine⟩
  · rintro ⟨atom, member, onLine⟩
    exact ⟨M.data.layerCutAtomEquivIdentity layer ⟨atom, member⟩,
      (M.data.layerCutRawIncidence_atomOnLine_naming_iff M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) ⟨atom, member⟩ line).mpr onLine⟩

/-- Actual nonempty bottom-end form is exactly original layer atom incidence. -/
theorem layerCut_bottomEnd_not_empty_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.ExactLayerLine layer) :
    (M.layerCut layer).data.incidence.edgeForm
        ((M.layerCut layer).wellFormed.lineEndWellFormed.bottomEndOf
          (M.data.layerCutLineEquivIdentity layer line)).1 ≠ .emptyEnd ↔
      M.data.incidence.LineIntersectsAtomSet (M.data.layers.atomsAt layer) line.1 :=
  (equation588_bottomEnd_not_empty_iff_atomBearing (M.layerCut layer).data.incidence
    (M.layerCut layer).wellFormed.linePathWellFormed
    (M.data.layerCutLineEquivIdentity layer line)).trans
      (layerCut_atomBearing_iff M layer line)

/-- An actual empty surrogate is precisely absence of original incidence
in that physical layer, not absence of the original particle line itself. -/
theorem layerCut_bottomEnd_empty_iff (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.ExactLayerLine layer) :
    (M.layerCut layer).data.incidence.edgeForm
        ((M.layerCut layer).wellFormed.lineEndWellFormed.bottomEndOf
          (M.data.layerCutLineEquivIdentity layer line)).1 = .emptyEnd ↔
      ¬ M.data.incidence.LineIntersectsAtomSet (M.data.layers.atomsAt layer) line.1 := by
  classical
  simpa only [not_not] using not_congr (layerCut_bottomEnd_not_empty_iff M layer line)

/-- The actual sequence occurrence is empty exactly at its own original
physical-layer atom gap, with its complete raw-line owner retained. -/
theorem layerCutOccurrence_empty_iff (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    {owner : Equation588PushoutLine
      (layerCutExactRegularSequence parameters ell M representative)}
    (occurrence : Equation588PushoutLineOccurrence
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    Equation588PushoutLineOccurrenceIsEmpty occurrence ↔
      ¬ M.data.incidence.LineIntersectsAtomSet
        (M.data.layers.atomsAt
          (layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1).1)
        (layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1).2.1 := by
  let layer := layerCutSourcePhysicalLayer parameters ell M representative occurrence.1.1
  let original := (M.data.layerCutLineEquivIdentity layer).symm occurrence.1.2
  have result := layerCut_bottomEnd_empty_iff M layer original
  change (M.layerCut layer).data.incidence.edgeForm
      ((M.layerCut layer).wellFormed.lineEndWellFormed.bottomEndOf
        (M.data.layerCutLineEquivIdentity layer
          ((M.data.layerCutLineEquivIdentity layer).symm occurrence.1.2))).1 = .emptyEnd ↔ _ at result
  rw [Equiv.apply_symm_apply] at result
  exact result

/-- Nonempty actual occurrences require real original atom incidence in
that same physical layer; no empty line becomes reflexively atom-bearing. -/
theorem layerCutOccurrence_not_empty_iff (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    {owner : Equation588PushoutLine
      (layerCutExactRegularSequence parameters ell M representative)}
    (occurrence : Equation588PushoutLineOccurrence
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence ↔
      M.data.incidence.LineIntersectsAtomSet
        (M.data.layers.atomsAt
          (layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1).1)
        (layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1).2.1 := by
  classical
  simpa only [not_not] using not_congr
    (layerCutOccurrence_empty_iff parameters ell M representative occurrence)

end

end Boltzmann.HardSphere
