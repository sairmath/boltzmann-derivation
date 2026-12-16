module

public import Boltzmann.Molecule.LayerCutLayerData
public import Boltzmann.Molecule.Labeling

/-!
# Original physical labels on actual temporal cut lines

The raw line naming is decoded before applying the original physical
label embedding. Thus no finite coordinate is confused with a physical
label. The complete local label image is the original occurring-label
image; the complete local root-label image is the original crossing-label
image. Both equalities retain actual line witnesses in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Restrict original physical labels along the exact named occurring-line carrier. -/
noncomputable def layerCutLineLabeling {ι : Type*} (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (labels : LineLabeling data.incidence ι) :
    LineLabeling (data.layerCutRawIncidence h layer linkCount) ι where
  toEmbedding := {
    toFun := fun line => labels ((data.layerCutLineEquivIdentity layer).symm line).1
    inj' := fun _ _ equal =>
      (data.layerCutLineEquivIdentity layer).symm.injective
        (Subtype.ext (labels.injective equal)) }

/-- Every named local line retains its very same original physical label. -/
theorem layerCutLineLabeling_naming {ι : Type*} (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (labels : LineLabeling data.incidence ι) (line : data.ExactLayerLine layer) :
    data.layerCutLineLabeling h layer linkCount labels
        (data.layerCutLineEquivIdentity layer line) = labels line.1 := by
  change labels ((data.layerCutLineEquivIdentity layer).symm
    (data.layerCutLineEquivIdentity layer line)).1 = labels line.1
  rw [data.layerCutLineEquivIdentity_symm_apply]

/-- The complete local label set is precisely the original occurring-label image. -/
theorem layerCutLineLabeling_labelSet {ι : Type*} [DecidableEq ι]
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (labels : LineLabeling data.incidence ι) :
    (data.layerCutLineLabeling h layer linkCount labels).labelSet =
      (data.layers.linesOccurringAt layer).image labels := by
  ext label
  rw [LineLabeling.mem_labelSet, Finset.mem_image]
  constructor
  · rintro ⟨namedLine, labeled⟩
    obtain ⟨line, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective namedLine
    exact ⟨line.1, line.2,
      (data.layerCutLineLabeling_naming h layer linkCount labels line).symm.trans labeled⟩
  · rintro ⟨line, occurs, labeled⟩
    refine ⟨data.layerCutLineEquivIdentity layer ⟨line, occurs⟩, ?_⟩
    exact (data.layerCutLineLabeling_naming
      h layer linkCount labels ⟨line, occurs⟩).trans labeled

/-- The complete local root-label set is the original crossing-label image. -/
theorem layerCutLineLabeling_rootLabelSet {ι : Type*} [DecidableEq ι]
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (labels : LineLabeling data.incidence ι) :
    (data.layerCutLineLabeling h layer linkCount labels).rootLabelSet
        (data.layerCutLayerData h layer linkCount) =
      (data.layers.linesCrossingAt layer).image labels := by
  ext label
  rw [LineLabeling.mem_rootLabelSet, Finset.mem_image]
  constructor
  · rintro ⟨namedLine, root, labeled⟩
    obtain ⟨line, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective namedLine
    refine ⟨line.1, (data.layers.mem_linesCrossingAt layer line.1).mpr
      ((data.layerCutLayerData_isRootLine_naming_iff h layer linkCount line).mp root), ?_⟩
    exact (data.layerCutLineLabeling_naming h layer linkCount labels line).symm.trans labeled
  · rintro ⟨line, crossing, labeled⟩
    let localLine : data.ExactLayerLine layer :=
      ⟨line, data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
    refine ⟨data.layerCutLineEquivIdentity layer localLine,
      (data.layerCutLayerData_isRootLine_naming_iff h layer linkCount localLine).mpr
        ((data.layers.mem_linesCrossingAt layer line).mp crossing), ?_⟩
    exact (data.layerCutLineLabeling_naming h layer linkCount labels localLine).trans labeled

end Boltzmann.Molecule.MoleculeData
