module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.LayerCutLabeling

/-!
# Actual labeled temporal cut molecules

A well-formed source labeled molecule yields an actual well-formed
temporal molecule with its ORIGINAL physical labels restricted along
the exact occurring-line decoder. Whole label images and root-label
images retain original occurrence and crossing, respectively.

No representative qualification, root-count bound, cluster condition,
forest, progressing predicate, quotient descent or reverse reassembly
is asserted by this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

/-- The actual labeled temporal piece, with derived well-formedness and
the same original physical label on each named occurring line. -/
noncomputable def layerCut (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) : LabeledMolecule where
  data := M.data.layerCutMoleculeData M.wellFormed layer
  wellFormed := M.data.layerCutMoleculeData_wellFormed M.wellFormed layer
  labels := M.data.layerCutLineLabeling M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) M.labels

/-- The stored molecule data is the actual constructed temporal data. -/
@[simp] theorem layerCut_data (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.layerCut layer).data =
      M.data.layerCutMoleculeData M.wellFormed layer := rfl

/-- The named local line retains its original physical natural-number label. -/
theorem layerCut_labels_naming (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.ExactLayerLine layer) :
    (M.layerCut layer).labels (M.data.layerCutLineEquivIdentity layer line) =
      M.labels line.1 :=
  M.data.layerCutLineLabeling_naming M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) M.labels line

/-- The complete labeled piece contains precisely the original occurring labels. -/
theorem layerCut_labelSet (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.layerCut layer).labels.labelSet =
      (M.data.layers.linesOccurringAt layer).image M.labels :=
  M.data.layerCutLineLabeling_labelSet M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) M.labels

/-- The complete local root-label set is precisely the original crossing-label set. -/
theorem layerCut_rootLabelSet (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.layerCut layer).labels.rootLabelSet (M.layerCut layer).data.layers =
      (M.data.layers.linesCrossingAt layer).image M.labels :=
  M.data.layerCutLineLabeling_rootLabelSet M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) M.labels

end Boltzmann.Molecule.LabeledMolecule
